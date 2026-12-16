// Play the same random games in the original 2048 and in this app, and compare every step.
//
//   git clone https://github.com/gabrielecirulli/2048 original
//   node SRC/TEST/compare_original.js <the program> original [games] [seed]
//
// The original's own files (js/grid.js, js/tile.js, js/game_manager.js) run unchanged. Only the window, the
// storage and Math.random are replaced, so that both games get the same random choices.
"use strict";
const fs = require("fs"), path = require("path"), vm = require("vm");
const { spawnSync } = require("child_process");
const [program, original, games = "200", seed = "1"] = process.argv.slice(2);

let state = BigInt(seed) * 2654435761n + 1n;
const next = () => { state = (state * 6364136223846793005n + 1442695040888963407n) % (1n << 64n); return Number(state >> 32n); };

let queue = [];
const sandbox = { Math: Object.create(Math, { random: { value: () => queue.shift()() } }), window: {} };
vm.createContext(sandbox);
for (const file of ["grid", "tile", "game_manager"])
  vm.runInContext(fs.readFileSync(path.join(original, "js", file + ".js"), "utf8"), sandbox);

let best = 0;
const Input = function () { this.on = () => {}; };
const Actuator = function () { this.actuate = () => {}; this.continueGame = () => {}; };
const Storage = function () {
  Object.assign(this, { getGameState: () => null, setGameState: () => {}, clearGameState: () => {},
    getBestScore: () => best, setBestScore: (b) => { best = b; } });
};
let game;
// The original draws the kind of tile first and then the cell.
const choose = (cell, kind) => [() => (kind % 10 < 9 ? 0.5 : 0.95),
  () => { const n = game.grid.availableCells().length; return ((cell % n) + 0.5) / n; }];
// Its constructor already needs random numbers, before `game` exists: begin with an empty set-up.
const setup = sandbox.GameManager.prototype.setup;
sandbox.GameManager.prototype.setup = function () {};
const begin = (rolls) => {
  if (!game) { game = new sandbox.GameManager(4, Input, Actuator, Storage); }
  queue = [...choose(rolls[0], rolls[1]), ...choose(rolls[2], rolls[3])];
  setup.call(game);
};
const text = () => {
  const cells = [];
  for (let y = 0; y < 4; y++) for (let x = 0; x < 4; x++) { const t = game.grid.cells[x][y]; cells.push(t ? t.value : 0); }
  const won = game.won && !game.keepPlaying && !game.over;
  return `2048 1 ${best} ${game.score} ${game.keepPlaying === true ? 1 : 0} ${cells.join(" ")}|${game.over ? 1 : 0} ${won ? 1 : 0}`;
};

begin([0, 0, 0, 0]);
const script = [""], expected = [text()];
let now = 0, moves = 0, wins = 0;
const event = (words, change) => {
  const rolls = [next(), next(), next(), next()];
  now += 3000;
  script.push(`${words} ${now} ${rolls.join(" ")}`);
  change(rolls);
  expected.push(text());
};
const directions = ["Up", "Right", "Down", "Left"];
for (let number = 0; number < Number(games); number++) {
  if (number) event("key r 0", begin);
  while (!game.over) {
    if (game.isGameTerminated()) {
      wins++;
      event("click 20000 56000", () => { game.keepPlaying = true; });
      continue;
    }
    // Prefer two directions, so that the games get longer.
    const k = next() % 100, d = k < 48 ? 3 : k < 94 ? 0 : k < 98 ? 1 : 2;
    const before = game.grid.serialize ? JSON.stringify(game.grid.serialize()) : "";
    event(`key ${directions[d]} 0`, (rolls) => { queue = choose(rolls[0], rolls[1]); game.move(d); });
    if (JSON.stringify(game.grid.serialize()) === before)
      event(`key ${directions[next() % 4]} 0`, (rolls) => {
        queue = choose(rolls[0], rolls[1]); game.move(directions.indexOf(script[script.length - 1].split(" ")[1])); });
    moves++;
  }
}
const run = spawnSync(program, ["--headless"], { input: script.join("\n"), encoding: "utf8", maxBuffer: 1 << 30 });
const lines = run.stdout.split("\n");
for (let i = 0; i < expected.length; i++) {
  const got = (lines[i] || "").split("|").slice(0, 2).join("|");
  if (got !== expected[i]) {
    console.error(`step ${i}, ${script[i]}\n original ${expected[i]}\n this app ${got}`);
    process.exit(1);
  }
}
console.log(`${games} games, ${moves} moves: the same as the original at every step (${wins} times 2048, best score ${best})`);
