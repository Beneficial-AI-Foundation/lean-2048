// Play the same random games in the original 2048 and in this app, and compare every step.
//
//   git clone https://github.com/gabrielecirulli/2048 original
//   node SRC/TEST/compare_original.js <the program> original [games] [seed]
//
// The original's own files (js/grid.js, js/tile.js, js/game_manager.js) run unchanged. Only its window, its storage
// and Math.random are replaced, so that both games get the same random choices. This app runs without its window.
// After `games` whole games, ten times as many short ones begin shortly before 2048 or on nearly full boards, so
// that winning, "Keep going" and a win on a full board are compared too.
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

let best = 0, saved = null, game;
const Input = function () { this.on = () => {}; };
const Actuator = function () { this.actuate = () => {}; this.continueGame = () => {}; };
const Storage = function () {
  Object.assign(this, { getGameState: () => saved, setGameState: () => {}, clearGameState: () => { saved = null; },
    getBestScore: () => best, setBestScore: (b) => { best = b; } });
};
const setup = sandbox.GameManager.prototype.setup;
sandbox.GameManager.prototype.setup = function () {};
game = new sandbox.GameManager(4, Input, Actuator, Storage);
// The original draws the kind of tile first and then the cell.
const choose = (cell, kind) => [() => (kind % 10 < 9 ? 0.5 : 0.95),
  () => { const n = game.grid.availableCells().length; return ((cell % n) + 0.5) / n; }];

const text = () => {
  const cells = [];
  for (let y = 0; y < 4; y++) for (let x = 0; x < 4; x++) { const t = game.grid.cells[x][y]; cells.push(t ? t.value : 0); }
  const won = game.won && !game.keepPlaying && !game.over;
  return `2048 1 ${best} ${game.score} ${game.keepPlaying === true ? 1 : 0} ${cells.join(" ")}|${game.over ? 1 : 0} ${won ? 1 : 0}`;
};

const directions = ["Up", "Right", "Down", "Left"];
const count = { moves: 0, won: 0, kept: 0, lost: 0, lostWith2048: 0 };
let script, expected, now;
const event = (words, change) => {
  const rolls = [next(), next(), next(), next()];
  now += 3000;
  script.push(`${words} ${now} ${rolls.join(" ")}`);
  change(rolls);
  expected.push(text());
};
const begin = (rolls) => {
  queue = [...choose(rolls[0], rolls[1]), ...choose(rolls[2], rolls[3])];
  setup.call(game);
};
const press = (d) => event(`key ${directions[d]} 0`, (rolls) => { queue = choose(rolls[0], rolls[1]); game.move(d); });

function play(limit) {
  for (let n = 0; n < limit && !game.over; n++) {
    if (game.isGameTerminated()) {
      count.won++;
      press(next() % 4); // must do nothing
      if (next() % 4 === 0) return;
      count.kept++;
      event("click 20000 56000", () => { game.keepPlaying = true; });
    }
    const k = next() % 100; // prefer two directions, so that the games get longer
    press(k < 48 ? 3 : k < 92 ? 0 : k < 96 ? 1 : 2);
    count.moves++;
  }
  if (game.over) {
    count.lost++;
    if (game.won && !game.keepPlaying) count.lostWith2048++;
    press(next() % 4); // must do nothing
  }
}
function compare() {
  const run = spawnSync(program, ["--headless"], { input: script.join("\n"), encoding: "utf8", maxBuffer: 1 << 30 });
  const lines = run.stdout.split("\n");
  expected.forEach((want, i) => {
    const got = (lines[i] || "").split("|").slice(0, 2).join("|");
    if (got !== want) {
      console.error(`step ${i}, ${script[i]}\n original ${want}\n this app ${got}`);
      process.exit(1);
    }
  });
}

script = [""]; now = 0;
begin([0, 0, 0, 0]);
expected = [text()];
for (let number = 0; number < Number(games); number++) {
  if (number) event("key r 0", begin);
  play(Infinity);
}
compare();

// Short games from a position near the end. One run of the program for each, because it opens one saved game.
for (let number = 0; number < 10 * Number(games); number++) {
  const full = next() % 2 === 0;
  const cells = Array.from({ length: 16 }, () => (next() % 100 < (full ? 6 : 45) ? 0 : 2 ** (1 + next() % 9)));
  const at = next() % 16, side = at % 4 < 3 && next() % 2 ? 1 : at < 12 ? 4 : -4;
  cells[at] = 1024;
  cells[at + side] = 1024;
  const points = 4 * (next() % 5000);
  best = points + 4 * (next() % 2) * (next() % 5000);
  saved = { grid: { size: 4, cells: [0, 1, 2, 3].map((x) => [0, 1, 2, 3].map((y) =>
    (cells[4 * y + x] ? { position: { x, y }, value: cells[4 * y + x] } : null))) },
    score: points, over: false, won: false, keepPlaying: false };
  setup.call(game);
  script = [text().split("|")[0]]; expected = [text()]; now = 0;
  if (side === 1 ? next() % 3 : 0) press(next() % 2 ? 1 : 3); else if (next() % 3) press(next() % 2 ? 0 : 2);
  play(25);
  compare();
}
console.log(`${games} whole games and ${10 * Number(games)} from shortly before the end, ${count.moves} moves: the same as the original at ` +
  `every step. ${count.won} times "You win!", ${count.kept} times "Keep going", ${count.lost} times "Game over!", ` +
  `${count.lostWith2048} of them at the moment of the first 2048.`);
if (Number(games) >= 100 && !(count.won && count.kept && count.lost && count.lostWith2048)) process.exit("not everything was reached");
