# The claims, and how they were tried

`Rules.lean` holds the words the claims are written with: the rule of 2048 for one line, what can be reached by
playing, and what can be read in the picture. It is written separately from the game, so that the two can be compared.

`Challenge.lean` and the folder `Challenge` hold all claims without their proofs (`sorry` stands in their place), for a
checker that compares them with the proved ones: 40 about the game (`../PROOF`) and, in `Challenge/Window`, eight about
the window on Linux (`../Window/Proof`). They are written by `../../TOOLS/claims.py`; nothing in
the app uses them.

Left out on purpose: that the same game, action and random numbers always give the same result. In Lean this is true of
every function, so it would say nothing about this game.

## Do the claims notice mistakes?

67 wrong versions of the game were made, and all claims were worked out on some 350 positions, about 1,100 moves and
18 moments of the animation. With the right game all of them held. With each wrong version at least one claim was
false. (`app_always_plays_by_the_rules` speaks about all sequences of reports at once and was not tried in this way.)

| Wrong version | A claim that is false then |
|---|---|
| **Moves** | |
| a merged tile may merge again; merging starts at the far side; up and down exchanged; two new tiles | `move_follows_the_rule` |
| a new tile after a useless move; moves count while "You win!" waits | `useless_move_changes_nothing` |
| the new tile always comes in the first empty cell | `every_empty_cell_has_an_equal_chance` |
| two of ten new tiles are a 4; a new tile is a 3 | `nine_of_ten_new_tiles_are_twos` |
| the new tile may land on another tile | `tiles_never_get_lost` |
| a row loses a cell | `board_is_four_by_four` |
| **New game** | |
| only one tile; the best score is cleared | `new_game_has_two_tiles` |
| always the same two cells; the first tile only in eight cells; the second never in the last cell | `new_game_prefers_no_cell` |
| **Score** | |
| merged tiles count half | `score_grows_by_the_merged_tiles` |
| the best score is one or 100 too high, or just the last score | `best_is_the_highest_score` |
| **Winning and losing** | |
| over as soon as the board is full; equal tiles in a column overlooked; won already at 1024 | `over_and_won_are_exact` |
| "Game over!" never shown | `game_over_is_shown_exactly_when_no_move_is_left` |
| "Game over!" flashes for a moment | `messages_are_always_true` |
| "You win!" comes back after "Keep going" | `keep_going_continues` |
| "You win!" drawn although "Keep going" was chosen | `win_is_shown_in_every_position` |
| "Keep going" works at any time, starts a new game, or is forgotten by the next move | `keep_going_is_remembered` |
| **Picture** | |
| rows and columns exchanged; the board mirrored | `picture_shows_the_board` |
| score and best score exchanged; their labels exchanged | `scores_are_shown` |
| the points of a move stay too long | `points_float_up` |
| points float up when the app is opened | `no_points_without_a_move` |
| **Animation** | |
| tiles glide from the wrong cell | `animation_begins_with_the_old_picture` |
| one tile does not glide; gliding tiles have the wrong number | `every_tile_glides_once` |
| tiles fly elsewhere in between; tiles vanish while they glide | `tiles_stay_on_their_way` |
| the screen stays at the first picture; the animation never begins; every key delays the messages | `screen_follows_the_game` |
| the window stops asking for pictures too early | `picture_comes_to_rest` |
| **Keys and buttons** | |
| W moves down; H moves right | `keys_do_what_they_should` |
| every key counts as pressed with Shift; Num Lock on Windows blocks the keys; Option on a Mac is not noticed; a Mac's arrow keys are blocked | `held_keys_are_recognised` |
| time, another key or a key with Shift plays or begins a new game | `everything_else_does_nothing` |
| no "New Game"; no "Keep going"; no buttons under the messages | `buttons_are_there_when_needed` |
| the button "Keep going" begins a new game | `buttons_do_what_they_say` |
| **Saving** | |
| a won game is not opened again; an empty line behind the text spoils it | `saved_game_comes_back` |
| a lost game is opened again | `lost_game_is_not_opened_again` |
| the best score is not saved; a higher one in the file is ignored | `saving_keeps_the_higher_best_score` |
| a damaged file costs the best score | `best_score_survives_a_damaged_file` |

The claims do not notice wrong colours, shapes in the wrong order on top of each other, or tiles that grow at the wrong
speed. These are compared with the original by eye, with screenshots.
