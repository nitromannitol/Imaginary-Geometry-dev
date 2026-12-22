# Root files of the open nodes 34.3, 34.4, 35.3 and 42.2

This branch is never merged into `main`. A root file derives a node, or one of its pieces, from smaller statements; the
open ones carry `sorry`. The head comment of each file names them. The folder is outside `IGBlueprint`, so no
build and no check sees it.

"Refereed TRUE" means that an independent reader found the statement true on paper; "not refereed" that only we have read
it. Modules are in `IGBlueprint/Lib`; the newest are on the branch `team/lead-stage` and not in `main` yet.

**34.3** (`RootCheck.lean`; six pieces, all refereed TRUE). Proved: `wideBlock`, `wideOrder`, `wideRemaining`, `wideCode`.
- `wideRoom`: only `pocket_lens` is open (`RoomRoot.lean`; `N34_3_Room` `wideRoom_of_pocket`). It is the existence of a
  calibrated lens between two whole lines that do not cross; `N34_4TwoWalls` `uniformize2` gives the lens, the calibration is open.
- `wideNoise`: open `disk_reading`, `off_window`, `off_transport`, `full_measurable`, `selection_law`
  (`NoiseRoot.lean`, `NoiseGivenRoot.lean`, `OffRoot.lean`). Not refereed.

**34.4** (`RootCheck.lean`; six pieces). Proved: `cofinalBanks`. Open:
- `bandRooms` (refereed TRUE): `orientation_band`, `lens_exists` (`RoomRoot.lean`; paper proof of the first in the comment).
- `bandOrder` (refereed TRUE): `branches_miss`, `room_ends`, and `band_lift`, the lift of the half contour into the closed
  band, which is the lift of 32.3 (`BandOrderRoot.lean`, `BlockRoot.lean`, `RoomConvexRoot.lean`).
- `markedCode` (refereed TRUE): `markedLines` (`MarkedRoot.lean`).
- `bandNoise` (refereed TRUE): `mark_lens`, `mark_measurable`, `mark_pocket`, `mark_event`, `noise_split`, `full_measurable`,
  `selection_law` (`NoiseMarkRoot.lean`).
- `bandReading`: first refereed "no supplier", later TRUE; we know no supplier for its inputs. Do not start it before that is settled.

The parts named after the colons are not refereed. Found false on the way and repaired in these files: the marked lens is not
unique if a wall may miss its end (the walls must be whole lines); a lens family given only on one sample (the statements
must be about the laws); the reader without `Cont44`; a common policy that compares invalid pieces.

**35.3** (`HandoverCheck.lean`; 14 pieces, all refereed TRUE, 13 proved in modules `N35_3...`). Open: `menu35`, reduced in
`MenuRoot.lean` to `disk_disk35`, `chord_disk35` (hard) and `disk_turn35`, all in the half-plane, not refereed.

**42.2** (`RootCheck.lean`; ten pieces, all refereed TRUE). Proved: `junction422`, `avoid422`, `signed422`, `permits422`. Open:
`kernel422`, `active422`, `move422`, `caps422`, `first422`, `carry422`.
