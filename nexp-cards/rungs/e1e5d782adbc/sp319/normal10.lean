import Mathlib

/-
  e1e5d782adbc/sp319/normal10.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_580a85ed.
-/

/-!
# A model of the field with 1024 elements

Elements: `none` (zero) and `some e` for `g^e`, `e : Fin 1023`, where `g` is a root of the polynomial over
`F_2` with bit mask 0x409. Multiplication adds exponents; addition uses the table `1 + g^d = g^(Z d)`.
The associativity check is cut into 512 blocks of 2 values of `b`.
-/

namespace SP314.B10

/-- The table packed in base 1024; digit 1023 means "no value" (`1 + 1 = 0`). -/
def big : ℕ := 2559862993198115115458469019473922363681148432557195216401378693667219510008314195787101616101170625415189897127481280177883154843456168521187187428023318248546743153712123965338783218562114728814846728125267455518015282441217147408786084153975070733357529689418051340721100193707045435601559784369881302337640614777619726602016231934662122192086046161762944311130205645851801282227843214210563649734339643636725586865756319225317875742760934656136628012791922487776036999299998174299610233182493359247991442238148065841096168218132601691546128464038398489885044945036961984483064425177410158514591376673377559117314499952286369183626475654619452776751112552553860585455605299514852887193941010177968994636402595162308941988398720584241991208644192067142498942844087382407123907629800766579040212906192066984810303882969641278521818054363992348622695540630686259544328557076775109781842628856229898131285322127914978788077577308319331306397388714653597580247687388068288449774611347388625726652335918434336519197477075197183825908449891953392809408052654061929981228606383473814187681241623253426588458039223998070749108680416393865592643001929603069251903729325637414488950810424575575992176700573686061570427251049819336401348068015925302002542372785733243863157922647733303620002680198736609623202795232001499653105964790751551605158825172107736477891365246851239488710334435554306680325842333245612938547415361873772897918243387182619173544526574047368223447256393491887232837839601715294270148332298430133942296803079960916585767485552928365669815662978401462720161349280083549775332688892095897828678652866885401404699936946395081067166395696399557097809740063465999220242064344093575518669459162688951938080939964703335409715913265994356673841612168976430967067113064246994013004000510626522960272141559269117797912387012203814840781692058215152042834080655033385121055074295275530817807280026050654283163805066564731722883633256927646303244897727338107341615186131086902918732817637778212194472965418740526314746291986420064835428214981884878936040398550073963785008452137348136876689996252143133710652363272581741891538243988517737348393664346125235010596316344077233841455860690441790798022587793119652821938227861574063657396499040602698414377881404873691783805705800476174015982263092961045024020299564174284643096229014852988219306303976969135991381386442336700836966832972457663763884573746338291184478725602892053420090817269090820103845295556350252256249210616699794183757783941680926620280920880859307163727318823329048488924236697463193856866568539981729277222676125990087303809526357673184820992189433045599158480745437849820753444854968845777715525596497861657427472466802915013337052923261300718928918024041639469203948623463409980294724043706160306198110907749355341305909460381552603911151015938970474473492635531627031932147978816815757434730922901199012118573219017602195896132785336028160872363872201887193175323774974851464944547206235183311750163940481962383042255086443080746388016550998190841625168128888935696584398513453455554567396395180793870335

def Z (d : Fin 1023) : Option (Fin 1023) :=
  if h : big / 1024 ^ d.val % 1024 < 1023 then some ⟨big / 1024 ^ d.val % 1024, h⟩ else none

abbrev F : Type := Option (Fin 1023)

def add : F → F → F
  | none, y => y
  | some i, none => some i
  | some i, some j => (Z (j - i)).map (i + ·)

def mul : F → F → F
  | some i, some j => some (i + j)
  | _, _ => none

def inv : F → F
  | some i => some (-i)
  | none => none

set_option maxRecDepth 100000 in
theorem comm0 : ∀ d : Fin 1023, add (some 0) (some d) = add (some d) (some 0) := by decide +kernel

set_option maxRecDepth 100000 in
theorem add_self' : ∀ x : F, add x x = none := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk0 : ∀ b : Fin 1023, b.val / 2 = 0 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk1 : ∀ b : Fin 1023, b.val / 2 = 1 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk2 : ∀ b : Fin 1023, b.val / 2 = 2 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk3 : ∀ b : Fin 1023, b.val / 2 = 3 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk4 : ∀ b : Fin 1023, b.val / 2 = 4 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk5 : ∀ b : Fin 1023, b.val / 2 = 5 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk6 : ∀ b : Fin 1023, b.val / 2 = 6 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk7 : ∀ b : Fin 1023, b.val / 2 = 7 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk8 : ∀ b : Fin 1023, b.val / 2 = 8 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk9 : ∀ b : Fin 1023, b.val / 2 = 9 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk10 : ∀ b : Fin 1023, b.val / 2 = 10 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk11 : ∀ b : Fin 1023, b.val / 2 = 11 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk12 : ∀ b : Fin 1023, b.val / 2 = 12 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk13 : ∀ b : Fin 1023, b.val / 2 = 13 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk14 : ∀ b : Fin 1023, b.val / 2 = 14 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk15 : ∀ b : Fin 1023, b.val / 2 = 15 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk16 : ∀ b : Fin 1023, b.val / 2 = 16 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk17 : ∀ b : Fin 1023, b.val / 2 = 17 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk18 : ∀ b : Fin 1023, b.val / 2 = 18 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk19 : ∀ b : Fin 1023, b.val / 2 = 19 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk20 : ∀ b : Fin 1023, b.val / 2 = 20 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk21 : ∀ b : Fin 1023, b.val / 2 = 21 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk22 : ∀ b : Fin 1023, b.val / 2 = 22 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk23 : ∀ b : Fin 1023, b.val / 2 = 23 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk24 : ∀ b : Fin 1023, b.val / 2 = 24 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk25 : ∀ b : Fin 1023, b.val / 2 = 25 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk26 : ∀ b : Fin 1023, b.val / 2 = 26 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk27 : ∀ b : Fin 1023, b.val / 2 = 27 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk28 : ∀ b : Fin 1023, b.val / 2 = 28 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk29 : ∀ b : Fin 1023, b.val / 2 = 29 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk30 : ∀ b : Fin 1023, b.val / 2 = 30 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk31 : ∀ b : Fin 1023, b.val / 2 = 31 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk32 : ∀ b : Fin 1023, b.val / 2 = 32 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk33 : ∀ b : Fin 1023, b.val / 2 = 33 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk34 : ∀ b : Fin 1023, b.val / 2 = 34 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk35 : ∀ b : Fin 1023, b.val / 2 = 35 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk36 : ∀ b : Fin 1023, b.val / 2 = 36 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk37 : ∀ b : Fin 1023, b.val / 2 = 37 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk38 : ∀ b : Fin 1023, b.val / 2 = 38 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk39 : ∀ b : Fin 1023, b.val / 2 = 39 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk40 : ∀ b : Fin 1023, b.val / 2 = 40 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk41 : ∀ b : Fin 1023, b.val / 2 = 41 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk42 : ∀ b : Fin 1023, b.val / 2 = 42 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk43 : ∀ b : Fin 1023, b.val / 2 = 43 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk44 : ∀ b : Fin 1023, b.val / 2 = 44 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk45 : ∀ b : Fin 1023, b.val / 2 = 45 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk46 : ∀ b : Fin 1023, b.val / 2 = 46 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk47 : ∀ b : Fin 1023, b.val / 2 = 47 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk48 : ∀ b : Fin 1023, b.val / 2 = 48 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk49 : ∀ b : Fin 1023, b.val / 2 = 49 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk50 : ∀ b : Fin 1023, b.val / 2 = 50 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk51 : ∀ b : Fin 1023, b.val / 2 = 51 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk52 : ∀ b : Fin 1023, b.val / 2 = 52 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_1

set_option maxRecDepth 100000 in
theorem blk53 : ∀ b : Fin 1023, b.val / 2 = 53 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk54 : ∀ b : Fin 1023, b.val / 2 = 54 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk55 : ∀ b : Fin 1023, b.val / 2 = 55 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk56 : ∀ b : Fin 1023, b.val / 2 = 56 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk57 : ∀ b : Fin 1023, b.val / 2 = 57 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk58 : ∀ b : Fin 1023, b.val / 2 = 58 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk59 : ∀ b : Fin 1023, b.val / 2 = 59 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk60 : ∀ b : Fin 1023, b.val / 2 = 60 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk61 : ∀ b : Fin 1023, b.val / 2 = 61 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk62 : ∀ b : Fin 1023, b.val / 2 = 62 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk63 : ∀ b : Fin 1023, b.val / 2 = 63 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk64 : ∀ b : Fin 1023, b.val / 2 = 64 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk65 : ∀ b : Fin 1023, b.val / 2 = 65 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk66 : ∀ b : Fin 1023, b.val / 2 = 66 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk67 : ∀ b : Fin 1023, b.val / 2 = 67 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk68 : ∀ b : Fin 1023, b.val / 2 = 68 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk69 : ∀ b : Fin 1023, b.val / 2 = 69 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk70 : ∀ b : Fin 1023, b.val / 2 = 70 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk71 : ∀ b : Fin 1023, b.val / 2 = 71 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk72 : ∀ b : Fin 1023, b.val / 2 = 72 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk73 : ∀ b : Fin 1023, b.val / 2 = 73 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk74 : ∀ b : Fin 1023, b.val / 2 = 74 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk75 : ∀ b : Fin 1023, b.val / 2 = 75 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk76 : ∀ b : Fin 1023, b.val / 2 = 76 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk77 : ∀ b : Fin 1023, b.val / 2 = 77 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk78 : ∀ b : Fin 1023, b.val / 2 = 78 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk79 : ∀ b : Fin 1023, b.val / 2 = 79 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk80 : ∀ b : Fin 1023, b.val / 2 = 80 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk81 : ∀ b : Fin 1023, b.val / 2 = 81 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk82 : ∀ b : Fin 1023, b.val / 2 = 82 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk83 : ∀ b : Fin 1023, b.val / 2 = 83 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk84 : ∀ b : Fin 1023, b.val / 2 = 84 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk85 : ∀ b : Fin 1023, b.val / 2 = 85 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk86 : ∀ b : Fin 1023, b.val / 2 = 86 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk87 : ∀ b : Fin 1023, b.val / 2 = 87 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk88 : ∀ b : Fin 1023, b.val / 2 = 88 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk89 : ∀ b : Fin 1023, b.val / 2 = 89 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk90 : ∀ b : Fin 1023, b.val / 2 = 90 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk91 : ∀ b : Fin 1023, b.val / 2 = 91 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk92 : ∀ b : Fin 1023, b.val / 2 = 92 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk93 : ∀ b : Fin 1023, b.val / 2 = 93 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk94 : ∀ b : Fin 1023, b.val / 2 = 94 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk95 : ∀ b : Fin 1023, b.val / 2 = 95 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk96 : ∀ b : Fin 1023, b.val / 2 = 96 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk97 : ∀ b : Fin 1023, b.val / 2 = 97 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk98 : ∀ b : Fin 1023, b.val / 2 = 98 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk99 : ∀ b : Fin 1023, b.val / 2 = 99 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk100 : ∀ b : Fin 1023, b.val / 2 = 100 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk101 : ∀ b : Fin 1023, b.val / 2 = 101 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk102 : ∀ b : Fin 1023, b.val / 2 = 102 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk103 : ∀ b : Fin 1023, b.val / 2 = 103 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk104 : ∀ b : Fin 1023, b.val / 2 = 104 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk105 : ∀ b : Fin 1023, b.val / 2 = 105 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk106 : ∀ b : Fin 1023, b.val / 2 = 106 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk107 : ∀ b : Fin 1023, b.val / 2 = 107 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk108 : ∀ b : Fin 1023, b.val / 2 = 108 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk109 : ∀ b : Fin 1023, b.val / 2 = 109 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk110 : ∀ b : Fin 1023, b.val / 2 = 110 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk111 : ∀ b : Fin 1023, b.val / 2 = 111 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk112 : ∀ b : Fin 1023, b.val / 2 = 112 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk113 : ∀ b : Fin 1023, b.val / 2 = 113 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk114 : ∀ b : Fin 1023, b.val / 2 = 114 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_2
theorem blk115 : ∀ b : Fin 1023, b.val / 2 = 115 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk116 : ∀ b : Fin 1023, b.val / 2 = 116 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk117 : ∀ b : Fin 1023, b.val / 2 = 117 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk118 : ∀ b : Fin 1023, b.val / 2 = 118 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk119 : ∀ b : Fin 1023, b.val / 2 = 119 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk120 : ∀ b : Fin 1023, b.val / 2 = 120 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk121 : ∀ b : Fin 1023, b.val / 2 = 121 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk122 : ∀ b : Fin 1023, b.val / 2 = 122 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk123 : ∀ b : Fin 1023, b.val / 2 = 123 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk124 : ∀ b : Fin 1023, b.val / 2 = 124 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk125 : ∀ b : Fin 1023, b.val / 2 = 125 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk126 : ∀ b : Fin 1023, b.val / 2 = 126 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk127 : ∀ b : Fin 1023, b.val / 2 = 127 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk128 : ∀ b : Fin 1023, b.val / 2 = 128 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk129 : ∀ b : Fin 1023, b.val / 2 = 129 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk130 : ∀ b : Fin 1023, b.val / 2 = 130 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk131 : ∀ b : Fin 1023, b.val / 2 = 131 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk132 : ∀ b : Fin 1023, b.val / 2 = 132 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk133 : ∀ b : Fin 1023, b.val / 2 = 133 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk134 : ∀ b : Fin 1023, b.val / 2 = 134 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk135 : ∀ b : Fin 1023, b.val / 2 = 135 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk136 : ∀ b : Fin 1023, b.val / 2 = 136 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk137 : ∀ b : Fin 1023, b.val / 2 = 137 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk138 : ∀ b : Fin 1023, b.val / 2 = 138 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk139 : ∀ b : Fin 1023, b.val / 2 = 139 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk140 : ∀ b : Fin 1023, b.val / 2 = 140 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk141 : ∀ b : Fin 1023, b.val / 2 = 141 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk142 : ∀ b : Fin 1023, b.val / 2 = 142 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk143 : ∀ b : Fin 1023, b.val / 2 = 143 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk144 : ∀ b : Fin 1023, b.val / 2 = 144 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk145 : ∀ b : Fin 1023, b.val / 2 = 145 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk146 : ∀ b : Fin 1023, b.val / 2 = 146 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk147 : ∀ b : Fin 1023, b.val / 2 = 147 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk148 : ∀ b : Fin 1023, b.val / 2 = 148 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk149 : ∀ b : Fin 1023, b.val / 2 = 149 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk150 : ∀ b : Fin 1023, b.val / 2 = 150 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk151 : ∀ b : Fin 1023, b.val / 2 = 151 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk152 : ∀ b : Fin 1023, b.val / 2 = 152 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk153 : ∀ b : Fin 1023, b.val / 2 = 153 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk154 : ∀ b : Fin 1023, b.val / 2 = 154 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk155 : ∀ b : Fin 1023, b.val / 2 = 155 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk156 : ∀ b : Fin 1023, b.val / 2 = 156 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk157 : ∀ b : Fin 1023, b.val / 2 = 157 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk158 : ∀ b : Fin 1023, b.val / 2 = 158 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk159 : ∀ b : Fin 1023, b.val / 2 = 159 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk160 : ∀ b : Fin 1023, b.val / 2 = 160 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk161 : ∀ b : Fin 1023, b.val / 2 = 161 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk162 : ∀ b : Fin 1023, b.val / 2 = 162 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk163 : ∀ b : Fin 1023, b.val / 2 = 163 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk164 : ∀ b : Fin 1023, b.val / 2 = 164 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk165 : ∀ b : Fin 1023, b.val / 2 = 165 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk166 : ∀ b : Fin 1023, b.val / 2 = 166 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk167 : ∀ b : Fin 1023, b.val / 2 = 167 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk168 : ∀ b : Fin 1023, b.val / 2 = 168 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk169 : ∀ b : Fin 1023, b.val / 2 = 169 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk170 : ∀ b : Fin 1023, b.val / 2 = 170 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk171 : ∀ b : Fin 1023, b.val / 2 = 171 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk172 : ∀ b : Fin 1023, b.val / 2 = 172 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk173 : ∀ b : Fin 1023, b.val / 2 = 173 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk174 : ∀ b : Fin 1023, b.val / 2 = 174 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk175 : ∀ b : Fin 1023, b.val / 2 = 175 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk176 : ∀ b : Fin 1023, b.val / 2 = 176 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk177 : ∀ b : Fin 1023, b.val / 2 = 177 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_3

set_option maxRecDepth 100000 in
theorem blk178 : ∀ b : Fin 1023, b.val / 2 = 178 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk179 : ∀ b : Fin 1023, b.val / 2 = 179 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk180 : ∀ b : Fin 1023, b.val / 2 = 180 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk181 : ∀ b : Fin 1023, b.val / 2 = 181 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk182 : ∀ b : Fin 1023, b.val / 2 = 182 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk183 : ∀ b : Fin 1023, b.val / 2 = 183 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk184 : ∀ b : Fin 1023, b.val / 2 = 184 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk185 : ∀ b : Fin 1023, b.val / 2 = 185 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk186 : ∀ b : Fin 1023, b.val / 2 = 186 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk187 : ∀ b : Fin 1023, b.val / 2 = 187 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk188 : ∀ b : Fin 1023, b.val / 2 = 188 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk189 : ∀ b : Fin 1023, b.val / 2 = 189 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk190 : ∀ b : Fin 1023, b.val / 2 = 190 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk191 : ∀ b : Fin 1023, b.val / 2 = 191 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk192 : ∀ b : Fin 1023, b.val / 2 = 192 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk193 : ∀ b : Fin 1023, b.val / 2 = 193 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk194 : ∀ b : Fin 1023, b.val / 2 = 194 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk195 : ∀ b : Fin 1023, b.val / 2 = 195 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk196 : ∀ b : Fin 1023, b.val / 2 = 196 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk197 : ∀ b : Fin 1023, b.val / 2 = 197 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk198 : ∀ b : Fin 1023, b.val / 2 = 198 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk199 : ∀ b : Fin 1023, b.val / 2 = 199 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk200 : ∀ b : Fin 1023, b.val / 2 = 200 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk201 : ∀ b : Fin 1023, b.val / 2 = 201 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk202 : ∀ b : Fin 1023, b.val / 2 = 202 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk203 : ∀ b : Fin 1023, b.val / 2 = 203 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk204 : ∀ b : Fin 1023, b.val / 2 = 204 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk205 : ∀ b : Fin 1023, b.val / 2 = 205 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk206 : ∀ b : Fin 1023, b.val / 2 = 206 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk207 : ∀ b : Fin 1023, b.val / 2 = 207 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk208 : ∀ b : Fin 1023, b.val / 2 = 208 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk209 : ∀ b : Fin 1023, b.val / 2 = 209 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk210 : ∀ b : Fin 1023, b.val / 2 = 210 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk211 : ∀ b : Fin 1023, b.val / 2 = 211 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk212 : ∀ b : Fin 1023, b.val / 2 = 212 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk213 : ∀ b : Fin 1023, b.val / 2 = 213 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk214 : ∀ b : Fin 1023, b.val / 2 = 214 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk215 : ∀ b : Fin 1023, b.val / 2 = 215 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk216 : ∀ b : Fin 1023, b.val / 2 = 216 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk217 : ∀ b : Fin 1023, b.val / 2 = 217 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk218 : ∀ b : Fin 1023, b.val / 2 = 218 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk219 : ∀ b : Fin 1023, b.val / 2 = 219 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk220 : ∀ b : Fin 1023, b.val / 2 = 220 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk221 : ∀ b : Fin 1023, b.val / 2 = 221 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk222 : ∀ b : Fin 1023, b.val / 2 = 222 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk223 : ∀ b : Fin 1023, b.val / 2 = 223 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk224 : ∀ b : Fin 1023, b.val / 2 = 224 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk225 : ∀ b : Fin 1023, b.val / 2 = 225 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk226 : ∀ b : Fin 1023, b.val / 2 = 226 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk227 : ∀ b : Fin 1023, b.val / 2 = 227 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk228 : ∀ b : Fin 1023, b.val / 2 = 228 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk229 : ∀ b : Fin 1023, b.val / 2 = 229 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk230 : ∀ b : Fin 1023, b.val / 2 = 230 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk231 : ∀ b : Fin 1023, b.val / 2 = 231 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk232 : ∀ b : Fin 1023, b.val / 2 = 232 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk233 : ∀ b : Fin 1023, b.val / 2 = 233 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk234 : ∀ b : Fin 1023, b.val / 2 = 234 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk235 : ∀ b : Fin 1023, b.val / 2 = 235 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk236 : ∀ b : Fin 1023, b.val / 2 = 236 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk237 : ∀ b : Fin 1023, b.val / 2 = 237 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk238 : ∀ b : Fin 1023, b.val / 2 = 238 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk239 : ∀ b : Fin 1023, b.val / 2 = 239 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_4
theorem blk240 : ∀ b : Fin 1023, b.val / 2 = 240 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk241 : ∀ b : Fin 1023, b.val / 2 = 241 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk242 : ∀ b : Fin 1023, b.val / 2 = 242 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk243 : ∀ b : Fin 1023, b.val / 2 = 243 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk244 : ∀ b : Fin 1023, b.val / 2 = 244 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk245 : ∀ b : Fin 1023, b.val / 2 = 245 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk246 : ∀ b : Fin 1023, b.val / 2 = 246 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk247 : ∀ b : Fin 1023, b.val / 2 = 247 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk248 : ∀ b : Fin 1023, b.val / 2 = 248 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk249 : ∀ b : Fin 1023, b.val / 2 = 249 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk250 : ∀ b : Fin 1023, b.val / 2 = 250 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk251 : ∀ b : Fin 1023, b.val / 2 = 251 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk252 : ∀ b : Fin 1023, b.val / 2 = 252 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk253 : ∀ b : Fin 1023, b.val / 2 = 253 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk254 : ∀ b : Fin 1023, b.val / 2 = 254 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk255 : ∀ b : Fin 1023, b.val / 2 = 255 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk256 : ∀ b : Fin 1023, b.val / 2 = 256 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk257 : ∀ b : Fin 1023, b.val / 2 = 257 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk258 : ∀ b : Fin 1023, b.val / 2 = 258 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk259 : ∀ b : Fin 1023, b.val / 2 = 259 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk260 : ∀ b : Fin 1023, b.val / 2 = 260 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk261 : ∀ b : Fin 1023, b.val / 2 = 261 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk262 : ∀ b : Fin 1023, b.val / 2 = 262 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk263 : ∀ b : Fin 1023, b.val / 2 = 263 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk264 : ∀ b : Fin 1023, b.val / 2 = 264 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk265 : ∀ b : Fin 1023, b.val / 2 = 265 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk266 : ∀ b : Fin 1023, b.val / 2 = 266 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk267 : ∀ b : Fin 1023, b.val / 2 = 267 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk268 : ∀ b : Fin 1023, b.val / 2 = 268 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk269 : ∀ b : Fin 1023, b.val / 2 = 269 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk270 : ∀ b : Fin 1023, b.val / 2 = 270 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk271 : ∀ b : Fin 1023, b.val / 2 = 271 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk272 : ∀ b : Fin 1023, b.val / 2 = 272 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk273 : ∀ b : Fin 1023, b.val / 2 = 273 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk274 : ∀ b : Fin 1023, b.val / 2 = 274 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk275 : ∀ b : Fin 1023, b.val / 2 = 275 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk276 : ∀ b : Fin 1023, b.val / 2 = 276 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk277 : ∀ b : Fin 1023, b.val / 2 = 277 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk278 : ∀ b : Fin 1023, b.val / 2 = 278 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk279 : ∀ b : Fin 1023, b.val / 2 = 279 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk280 : ∀ b : Fin 1023, b.val / 2 = 280 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk281 : ∀ b : Fin 1023, b.val / 2 = 281 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk282 : ∀ b : Fin 1023, b.val / 2 = 282 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk283 : ∀ b : Fin 1023, b.val / 2 = 283 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk284 : ∀ b : Fin 1023, b.val / 2 = 284 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk285 : ∀ b : Fin 1023, b.val / 2 = 285 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk286 : ∀ b : Fin 1023, b.val / 2 = 286 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk287 : ∀ b : Fin 1023, b.val / 2 = 287 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk288 : ∀ b : Fin 1023, b.val / 2 = 288 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk289 : ∀ b : Fin 1023, b.val / 2 = 289 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk290 : ∀ b : Fin 1023, b.val / 2 = 290 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk291 : ∀ b : Fin 1023, b.val / 2 = 291 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk292 : ∀ b : Fin 1023, b.val / 2 = 292 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk293 : ∀ b : Fin 1023, b.val / 2 = 293 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk294 : ∀ b : Fin 1023, b.val / 2 = 294 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk295 : ∀ b : Fin 1023, b.val / 2 = 295 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk296 : ∀ b : Fin 1023, b.val / 2 = 296 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk297 : ∀ b : Fin 1023, b.val / 2 = 297 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk298 : ∀ b : Fin 1023, b.val / 2 = 298 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk299 : ∀ b : Fin 1023, b.val / 2 = 299 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk300 : ∀ b : Fin 1023, b.val / 2 = 300 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk301 : ∀ b : Fin 1023, b.val / 2 = 301 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk302 : ∀ b : Fin 1023, b.val / 2 = 302 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_5

set_option maxRecDepth 100000 in
theorem blk303 : ∀ b : Fin 1023, b.val / 2 = 303 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk304 : ∀ b : Fin 1023, b.val / 2 = 304 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk305 : ∀ b : Fin 1023, b.val / 2 = 305 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk306 : ∀ b : Fin 1023, b.val / 2 = 306 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk307 : ∀ b : Fin 1023, b.val / 2 = 307 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk308 : ∀ b : Fin 1023, b.val / 2 = 308 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk309 : ∀ b : Fin 1023, b.val / 2 = 309 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk310 : ∀ b : Fin 1023, b.val / 2 = 310 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk311 : ∀ b : Fin 1023, b.val / 2 = 311 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk312 : ∀ b : Fin 1023, b.val / 2 = 312 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk313 : ∀ b : Fin 1023, b.val / 2 = 313 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk314 : ∀ b : Fin 1023, b.val / 2 = 314 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk315 : ∀ b : Fin 1023, b.val / 2 = 315 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk316 : ∀ b : Fin 1023, b.val / 2 = 316 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk317 : ∀ b : Fin 1023, b.val / 2 = 317 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk318 : ∀ b : Fin 1023, b.val / 2 = 318 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk319 : ∀ b : Fin 1023, b.val / 2 = 319 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk320 : ∀ b : Fin 1023, b.val / 2 = 320 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk321 : ∀ b : Fin 1023, b.val / 2 = 321 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk322 : ∀ b : Fin 1023, b.val / 2 = 322 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk323 : ∀ b : Fin 1023, b.val / 2 = 323 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk324 : ∀ b : Fin 1023, b.val / 2 = 324 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk325 : ∀ b : Fin 1023, b.val / 2 = 325 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk326 : ∀ b : Fin 1023, b.val / 2 = 326 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk327 : ∀ b : Fin 1023, b.val / 2 = 327 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk328 : ∀ b : Fin 1023, b.val / 2 = 328 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk329 : ∀ b : Fin 1023, b.val / 2 = 329 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk330 : ∀ b : Fin 1023, b.val / 2 = 330 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk331 : ∀ b : Fin 1023, b.val / 2 = 331 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk332 : ∀ b : Fin 1023, b.val / 2 = 332 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk333 : ∀ b : Fin 1023, b.val / 2 = 333 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk334 : ∀ b : Fin 1023, b.val / 2 = 334 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk335 : ∀ b : Fin 1023, b.val / 2 = 335 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk336 : ∀ b : Fin 1023, b.val / 2 = 336 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk337 : ∀ b : Fin 1023, b.val / 2 = 337 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk338 : ∀ b : Fin 1023, b.val / 2 = 338 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk339 : ∀ b : Fin 1023, b.val / 2 = 339 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk340 : ∀ b : Fin 1023, b.val / 2 = 340 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk341 : ∀ b : Fin 1023, b.val / 2 = 341 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk342 : ∀ b : Fin 1023, b.val / 2 = 342 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk343 : ∀ b : Fin 1023, b.val / 2 = 343 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk344 : ∀ b : Fin 1023, b.val / 2 = 344 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk345 : ∀ b : Fin 1023, b.val / 2 = 345 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk346 : ∀ b : Fin 1023, b.val / 2 = 346 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk347 : ∀ b : Fin 1023, b.val / 2 = 347 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk348 : ∀ b : Fin 1023, b.val / 2 = 348 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk349 : ∀ b : Fin 1023, b.val / 2 = 349 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk350 : ∀ b : Fin 1023, b.val / 2 = 350 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk351 : ∀ b : Fin 1023, b.val / 2 = 351 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk352 : ∀ b : Fin 1023, b.val / 2 = 352 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk353 : ∀ b : Fin 1023, b.val / 2 = 353 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk354 : ∀ b : Fin 1023, b.val / 2 = 354 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk355 : ∀ b : Fin 1023, b.val / 2 = 355 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk356 : ∀ b : Fin 1023, b.val / 2 = 356 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk357 : ∀ b : Fin 1023, b.val / 2 = 357 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk358 : ∀ b : Fin 1023, b.val / 2 = 358 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk359 : ∀ b : Fin 1023, b.val / 2 = 359 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk360 : ∀ b : Fin 1023, b.val / 2 = 360 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk361 : ∀ b : Fin 1023, b.val / 2 = 361 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk362 : ∀ b : Fin 1023, b.val / 2 = 362 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk363 : ∀ b : Fin 1023, b.val / 2 = 363 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk364 : ∀ b : Fin 1023, b.val / 2 = 364 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_6
theorem blk365 : ∀ b : Fin 1023, b.val / 2 = 365 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk366 : ∀ b : Fin 1023, b.val / 2 = 366 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk367 : ∀ b : Fin 1023, b.val / 2 = 367 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk368 : ∀ b : Fin 1023, b.val / 2 = 368 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk369 : ∀ b : Fin 1023, b.val / 2 = 369 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk370 : ∀ b : Fin 1023, b.val / 2 = 370 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk371 : ∀ b : Fin 1023, b.val / 2 = 371 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk372 : ∀ b : Fin 1023, b.val / 2 = 372 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk373 : ∀ b : Fin 1023, b.val / 2 = 373 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk374 : ∀ b : Fin 1023, b.val / 2 = 374 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk375 : ∀ b : Fin 1023, b.val / 2 = 375 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk376 : ∀ b : Fin 1023, b.val / 2 = 376 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk377 : ∀ b : Fin 1023, b.val / 2 = 377 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk378 : ∀ b : Fin 1023, b.val / 2 = 378 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk379 : ∀ b : Fin 1023, b.val / 2 = 379 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk380 : ∀ b : Fin 1023, b.val / 2 = 380 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk381 : ∀ b : Fin 1023, b.val / 2 = 381 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk382 : ∀ b : Fin 1023, b.val / 2 = 382 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk383 : ∀ b : Fin 1023, b.val / 2 = 383 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk384 : ∀ b : Fin 1023, b.val / 2 = 384 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk385 : ∀ b : Fin 1023, b.val / 2 = 385 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk386 : ∀ b : Fin 1023, b.val / 2 = 386 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk387 : ∀ b : Fin 1023, b.val / 2 = 387 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk388 : ∀ b : Fin 1023, b.val / 2 = 388 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk389 : ∀ b : Fin 1023, b.val / 2 = 389 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk390 : ∀ b : Fin 1023, b.val / 2 = 390 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk391 : ∀ b : Fin 1023, b.val / 2 = 391 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk392 : ∀ b : Fin 1023, b.val / 2 = 392 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk393 : ∀ b : Fin 1023, b.val / 2 = 393 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk394 : ∀ b : Fin 1023, b.val / 2 = 394 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk395 : ∀ b : Fin 1023, b.val / 2 = 395 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk396 : ∀ b : Fin 1023, b.val / 2 = 396 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk397 : ∀ b : Fin 1023, b.val / 2 = 397 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk398 : ∀ b : Fin 1023, b.val / 2 = 398 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk399 : ∀ b : Fin 1023, b.val / 2 = 399 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk400 : ∀ b : Fin 1023, b.val / 2 = 400 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk401 : ∀ b : Fin 1023, b.val / 2 = 401 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk402 : ∀ b : Fin 1023, b.val / 2 = 402 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk403 : ∀ b : Fin 1023, b.val / 2 = 403 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk404 : ∀ b : Fin 1023, b.val / 2 = 404 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk405 : ∀ b : Fin 1023, b.val / 2 = 405 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk406 : ∀ b : Fin 1023, b.val / 2 = 406 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk407 : ∀ b : Fin 1023, b.val / 2 = 407 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk408 : ∀ b : Fin 1023, b.val / 2 = 408 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk409 : ∀ b : Fin 1023, b.val / 2 = 409 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk410 : ∀ b : Fin 1023, b.val / 2 = 410 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk411 : ∀ b : Fin 1023, b.val / 2 = 411 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk412 : ∀ b : Fin 1023, b.val / 2 = 412 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk413 : ∀ b : Fin 1023, b.val / 2 = 413 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk414 : ∀ b : Fin 1023, b.val / 2 = 414 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk415 : ∀ b : Fin 1023, b.val / 2 = 415 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk416 : ∀ b : Fin 1023, b.val / 2 = 416 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk417 : ∀ b : Fin 1023, b.val / 2 = 417 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk418 : ∀ b : Fin 1023, b.val / 2 = 418 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk419 : ∀ b : Fin 1023, b.val / 2 = 419 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk420 : ∀ b : Fin 1023, b.val / 2 = 420 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk421 : ∀ b : Fin 1023, b.val / 2 = 421 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk422 : ∀ b : Fin 1023, b.val / 2 = 422 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk423 : ∀ b : Fin 1023, b.val / 2 = 423 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk424 : ∀ b : Fin 1023, b.val / 2 = 424 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk425 : ∀ b : Fin 1023, b.val / 2 = 425 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk426 : ∀ b : Fin 1023, b.val / 2 = 426 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk427 : ∀ b : Fin 1023, b.val / 2 = 427 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_7

set_option maxRecDepth 100000 in
theorem blk428 : ∀ b : Fin 1023, b.val / 2 = 428 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk429 : ∀ b : Fin 1023, b.val / 2 = 429 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk430 : ∀ b : Fin 1023, b.val / 2 = 430 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk431 : ∀ b : Fin 1023, b.val / 2 = 431 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk432 : ∀ b : Fin 1023, b.val / 2 = 432 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk433 : ∀ b : Fin 1023, b.val / 2 = 433 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk434 : ∀ b : Fin 1023, b.val / 2 = 434 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk435 : ∀ b : Fin 1023, b.val / 2 = 435 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk436 : ∀ b : Fin 1023, b.val / 2 = 436 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk437 : ∀ b : Fin 1023, b.val / 2 = 437 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk438 : ∀ b : Fin 1023, b.val / 2 = 438 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk439 : ∀ b : Fin 1023, b.val / 2 = 439 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk440 : ∀ b : Fin 1023, b.val / 2 = 440 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk441 : ∀ b : Fin 1023, b.val / 2 = 441 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk442 : ∀ b : Fin 1023, b.val / 2 = 442 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk443 : ∀ b : Fin 1023, b.val / 2 = 443 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk444 : ∀ b : Fin 1023, b.val / 2 = 444 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk445 : ∀ b : Fin 1023, b.val / 2 = 445 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk446 : ∀ b : Fin 1023, b.val / 2 = 446 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk447 : ∀ b : Fin 1023, b.val / 2 = 447 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk448 : ∀ b : Fin 1023, b.val / 2 = 448 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk449 : ∀ b : Fin 1023, b.val / 2 = 449 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk450 : ∀ b : Fin 1023, b.val / 2 = 450 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk451 : ∀ b : Fin 1023, b.val / 2 = 451 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk452 : ∀ b : Fin 1023, b.val / 2 = 452 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk453 : ∀ b : Fin 1023, b.val / 2 = 453 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk454 : ∀ b : Fin 1023, b.val / 2 = 454 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk455 : ∀ b : Fin 1023, b.val / 2 = 455 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk456 : ∀ b : Fin 1023, b.val / 2 = 456 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk457 : ∀ b : Fin 1023, b.val / 2 = 457 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk458 : ∀ b : Fin 1023, b.val / 2 = 458 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk459 : ∀ b : Fin 1023, b.val / 2 = 459 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk460 : ∀ b : Fin 1023, b.val / 2 = 460 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk461 : ∀ b : Fin 1023, b.val / 2 = 461 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk462 : ∀ b : Fin 1023, b.val / 2 = 462 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk463 : ∀ b : Fin 1023, b.val / 2 = 463 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk464 : ∀ b : Fin 1023, b.val / 2 = 464 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk465 : ∀ b : Fin 1023, b.val / 2 = 465 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk466 : ∀ b : Fin 1023, b.val / 2 = 466 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk467 : ∀ b : Fin 1023, b.val / 2 = 467 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk468 : ∀ b : Fin 1023, b.val / 2 = 468 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk469 : ∀ b : Fin 1023, b.val / 2 = 469 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk470 : ∀ b : Fin 1023, b.val / 2 = 470 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk471 : ∀ b : Fin 1023, b.val / 2 = 471 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk472 : ∀ b : Fin 1023, b.val / 2 = 472 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk473 : ∀ b : Fin 1023, b.val / 2 = 473 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk474 : ∀ b : Fin 1023, b.val / 2 = 474 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk475 : ∀ b : Fin 1023, b.val / 2 = 475 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk476 : ∀ b : Fin 1023, b.val / 2 = 476 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk477 : ∀ b : Fin 1023, b.val / 2 = 477 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk478 : ∀ b : Fin 1023, b.val / 2 = 478 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk479 : ∀ b : Fin 1023, b.val / 2 = 479 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk480 : ∀ b : Fin 1023, b.val / 2 = 480 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk481 : ∀ b : Fin 1023, b.val / 2 = 481 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk482 : ∀ b : Fin 1023, b.val / 2 = 482 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk483 : ∀ b : Fin 1023, b.val / 2 = 483 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk484 : ∀ b : Fin 1023, b.val / 2 = 484 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk485 : ∀ b : Fin 1023, b.val / 2 = 485 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk486 : ∀ b : Fin 1023, b.val / 2 = 486 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk487 : ∀ b : Fin 1023, b.val / 2 = 487 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk488 : ∀ b : Fin 1023, b.val / 2 = 488 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk489 : ∀ b : Fin 1023, b.val / 2 = 489 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_8
theorem blk490 : ∀ b : Fin 1023, b.val / 2 = 490 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk491 : ∀ b : Fin 1023, b.val / 2 = 491 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk492 : ∀ b : Fin 1023, b.val / 2 = 492 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk493 : ∀ b : Fin 1023, b.val / 2 = 493 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk494 : ∀ b : Fin 1023, b.val / 2 = 494 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk495 : ∀ b : Fin 1023, b.val / 2 = 495 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk496 : ∀ b : Fin 1023, b.val / 2 = 496 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk497 : ∀ b : Fin 1023, b.val / 2 = 497 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk498 : ∀ b : Fin 1023, b.val / 2 = 498 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk499 : ∀ b : Fin 1023, b.val / 2 = 499 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk500 : ∀ b : Fin 1023, b.val / 2 = 500 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk501 : ∀ b : Fin 1023, b.val / 2 = 501 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk502 : ∀ b : Fin 1023, b.val / 2 = 502 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk503 : ∀ b : Fin 1023, b.val / 2 = 503 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk504 : ∀ b : Fin 1023, b.val / 2 = 504 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk505 : ∀ b : Fin 1023, b.val / 2 = 505 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk506 : ∀ b : Fin 1023, b.val / 2 = 506 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk507 : ∀ b : Fin 1023, b.val / 2 = 507 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk508 : ∀ b : Fin 1023, b.val / 2 = 508 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk509 : ∀ b : Fin 1023, b.val / 2 = 509 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk510 : ∀ b : Fin 1023, b.val / 2 = 510 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk511 : ∀ b : Fin 1023, b.val / 2 = 511 → ∀ c : Fin 1023,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

private theorem wm__gh_jkivilin_580a85ed_8 : True := trivial

theorem assoc0 (b c : Fin 1023) : add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by
  have h : b.val / 2 < 512 := by have := b.isLt; omega
  interval_cases hq : b.val / 2
  · exact blk0 b hq c
  · exact blk1 b hq c
  · exact blk2 b hq c
  · exact blk3 b hq c
  · exact blk4 b hq c
  · exact blk5 b hq c
  · exact blk6 b hq c
  · exact blk7 b hq c
  · exact blk8 b hq c
  · exact blk9 b hq c
  · exact blk10 b hq c
  · exact blk11 b hq c
  · exact blk12 b hq c
  · exact blk13 b hq c
  · exact blk14 b hq c
  · exact blk15 b hq c
  · exact blk16 b hq c
  · exact blk17 b hq c
  · exact blk18 b hq c
  · exact blk19 b hq c
  · exact blk20 b hq c
  · exact blk21 b hq c
  · exact blk22 b hq c
  · exact blk23 b hq c
  · exact blk24 b hq c
  · exact blk25 b hq c
  · exact blk26 b hq c
  · exact blk27 b hq c
  · exact blk28 b hq c
  · exact blk29 b hq c
  · exact blk30 b hq c
  · exact blk31 b hq c
  · exact blk32 b hq c
  · exact blk33 b hq c
  · exact blk34 b hq c
  · exact blk35 b hq c
  · exact blk36 b hq c
  · exact blk37 b hq c
  · exact blk38 b hq c
  · exact blk39 b hq c
  · exact blk40 b hq c
  · exact blk41 b hq c
  · exact blk42 b hq c
  · exact blk43 b hq c
  · exact blk44 b hq c
  · exact blk45 b hq c
  · exact blk46 b hq c
  · exact blk47 b hq c
  · exact blk48 b hq c
  · exact blk49 b hq c
  · exact blk50 b hq c
  · exact blk51 b hq c
  · exact blk52 b hq c
  · exact blk53 b hq c
  · exact blk54 b hq c
  · exact blk55 b hq c
  · exact blk56 b hq c
  · exact blk57 b hq c
  · exact blk58 b hq c
  · exact blk59 b hq c
  · exact blk60 b hq c
  · exact blk61 b hq c
  · exact blk62 b hq c
  · exact blk63 b hq c
  · exact blk64 b hq c
  · exact blk65 b hq c
  · exact blk66 b hq c
  · exact blk67 b hq c
  · exact blk68 b hq c
  · exact blk69 b hq c
  · exact blk70 b hq c
  · exact blk71 b hq c
  · exact blk72 b hq c
  · exact blk73 b hq c
  · exact blk74 b hq c
  · exact blk75 b hq c
  · exact blk76 b hq c
  · exact blk77 b hq c
  · exact blk78 b hq c
  · exact blk79 b hq c
  · exact blk80 b hq c
  · exact blk81 b hq c
  · exact blk82 b hq c
  · exact blk83 b hq c
  · exact blk84 b hq c
  · exact blk85 b hq c
  · exact blk86 b hq c
  · exact blk87 b hq c
  · exact blk88 b hq c
  · exact blk89 b hq c
  · exact blk90 b hq c
  · exact blk91 b hq c
  · exact blk92 b hq c
  · exact blk93 b hq c
  · exact blk94 b hq c
  · exact blk95 b hq c
  · exact blk96 b hq c
  · exact blk97 b hq c
  · exact blk98 b hq c
  · exact blk99 b hq c
  · exact blk100 b hq c
  · exact blk101 b hq c
  · exact blk102 b hq c
  · exact blk103 b hq c
  · exact blk104 b hq c
  · exact blk105 b hq c
  · exact blk106 b hq c
  · exact blk107 b hq c
  · exact blk108 b hq c
  · exact blk109 b hq c
  · exact blk110 b hq c
  · exact blk111 b hq c
  · exact blk112 b hq c
  · exact blk113 b hq c
  · exact blk114 b hq c
  · exact blk115 b hq c
  · exact blk116 b hq c
  · exact blk117 b hq c
  · exact blk118 b hq c
  · exact blk119 b hq c
  · exact blk120 b hq c
  · exact blk121 b hq c
  · exact blk122 b hq c
  · exact blk123 b hq c
  · exact blk124 b hq c
  · exact blk125 b hq c
  · exact blk126 b hq c
  · exact blk127 b hq c
  · exact blk128 b hq c
  · exact blk129 b hq c
  · exact blk130 b hq c
  · exact blk131 b hq c
  · exact blk132 b hq c
  · exact blk133 b hq c
  · exact blk134 b hq c
  · exact blk135 b hq c
  · exact blk136 b hq c
  · exact blk137 b hq c
  · exact blk138 b hq c
  · exact blk139 b hq c
  · exact blk140 b hq c
  · exact blk141 b hq c
  · exact blk142 b hq c
  · exact blk143 b hq c
  · exact blk144 b hq c
  · exact blk145 b hq c
  · exact blk146 b hq c
  · exact blk147 b hq c
  · exact blk148 b hq c
  · exact blk149 b hq c
  · exact blk150 b hq c
  · exact blk151 b hq c
  · exact blk152 b hq c
  · exact blk153 b hq c
  · exact blk154 b hq c
  · exact blk155 b hq c
  · exact blk156 b hq c
  · exact blk157 b hq c
  · exact blk158 b hq c
  · exact blk159 b hq c
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_9
  · exact blk160 b hq c
  · exact blk161 b hq c
  · exact blk162 b hq c
  · exact blk163 b hq c
  · exact blk164 b hq c
  · exact blk165 b hq c
  · exact blk166 b hq c
  · exact blk167 b hq c
  · exact blk168 b hq c
  · exact blk169 b hq c
  · exact blk170 b hq c
  · exact blk171 b hq c
  · exact blk172 b hq c
  · exact blk173 b hq c
  · exact blk174 b hq c
  · exact blk175 b hq c
  · exact blk176 b hq c
  · exact blk177 b hq c
  · exact blk178 b hq c
  · exact blk179 b hq c
  · exact blk180 b hq c
  · exact blk181 b hq c
  · exact blk182 b hq c
  · exact blk183 b hq c
  · exact blk184 b hq c
  · exact blk185 b hq c
  · exact blk186 b hq c
  · exact blk187 b hq c
  · exact blk188 b hq c
  · exact blk189 b hq c
  · exact blk190 b hq c
  · exact blk191 b hq c
  · exact blk192 b hq c
  · exact blk193 b hq c
  · exact blk194 b hq c
  · exact blk195 b hq c
  · exact blk196 b hq c
  · exact blk197 b hq c
  · exact blk198 b hq c
  · exact blk199 b hq c
  · exact blk200 b hq c
  · exact blk201 b hq c
  · exact blk202 b hq c
  · exact blk203 b hq c
  · exact blk204 b hq c
  · exact blk205 b hq c
  · exact blk206 b hq c
  · exact blk207 b hq c
  · exact blk208 b hq c
  · exact blk209 b hq c
  · exact blk210 b hq c
  · exact blk211 b hq c
  · exact blk212 b hq c
  · exact blk213 b hq c
  · exact blk214 b hq c
  · exact blk215 b hq c
  · exact blk216 b hq c
  · exact blk217 b hq c
  · exact blk218 b hq c
  · exact blk219 b hq c
  · exact blk220 b hq c
  · exact blk221 b hq c
  · exact blk222 b hq c
  · exact blk223 b hq c
  · exact blk224 b hq c
  · exact blk225 b hq c
  · exact blk226 b hq c
  · exact blk227 b hq c
  · exact blk228 b hq c
  · exact blk229 b hq c
  · exact blk230 b hq c
  · exact blk231 b hq c
  · exact blk232 b hq c
  · exact blk233 b hq c
  · exact blk234 b hq c
  · exact blk235 b hq c
  · exact blk236 b hq c
  · exact blk237 b hq c
  · exact blk238 b hq c
  · exact blk239 b hq c
  · exact blk240 b hq c
  · exact blk241 b hq c
  · exact blk242 b hq c
  · exact blk243 b hq c
  · exact blk244 b hq c
  · exact blk245 b hq c
  · exact blk246 b hq c
  · exact blk247 b hq c
  · exact blk248 b hq c
  · exact blk249 b hq c
  · exact blk250 b hq c
  · exact blk251 b hq c
  · exact blk252 b hq c
  · exact blk253 b hq c
  · exact blk254 b hq c
  · exact blk255 b hq c
  · exact blk256 b hq c
  · exact blk257 b hq c
  · exact blk258 b hq c
  · exact blk259 b hq c
  · exact blk260 b hq c
  · exact blk261 b hq c
  · exact blk262 b hq c
  · exact blk263 b hq c
  · exact blk264 b hq c
  · exact blk265 b hq c
  · exact blk266 b hq c
  · exact blk267 b hq c
  · exact blk268 b hq c
  · exact blk269 b hq c
  · exact blk270 b hq c
  · exact blk271 b hq c
  · exact blk272 b hq c
  · exact blk273 b hq c
  · exact blk274 b hq c
  · exact blk275 b hq c
  · exact blk276 b hq c
  · exact blk277 b hq c
  · exact blk278 b hq c
  · exact blk279 b hq c
  · exact blk280 b hq c
  · exact blk281 b hq c
  · exact blk282 b hq c
  · exact blk283 b hq c
  · exact blk284 b hq c
  · exact blk285 b hq c
  · exact blk286 b hq c
  · exact blk287 b hq c
  · exact blk288 b hq c
  · exact blk289 b hq c
  · exact blk290 b hq c
  · exact blk291 b hq c
  · exact blk292 b hq c
  · exact blk293 b hq c
  · exact blk294 b hq c
  · exact blk295 b hq c
  · exact blk296 b hq c
  · exact blk297 b hq c
  · exact blk298 b hq c
  · exact blk299 b hq c
  · exact blk300 b hq c
  · exact blk301 b hq c
  · exact blk302 b hq c
  · exact blk303 b hq c
  · exact blk304 b hq c
  · exact blk305 b hq c
  · exact blk306 b hq c
  · exact blk307 b hq c
  · exact blk308 b hq c
  · exact blk309 b hq c
  · exact blk310 b hq c
  · exact blk311 b hq c
  · exact blk312 b hq c
  · exact blk313 b hq c
  · exact blk314 b hq c
  · exact blk315 b hq c
  · exact blk316 b hq c
  · exact blk317 b hq c
  · exact blk318 b hq c
  · exact blk319 b hq c
  · exact blk320 b hq c
  · exact blk321 b hq c
  · exact blk322 b hq c
  · exact blk323 b hq c
  · exact blk324 b hq c
  · exact blk325 b hq c
  · exact blk326 b hq c
  · exact blk327 b hq c
  · exact blk328 b hq c
  · exact blk329 b hq c
  · exact blk330 b hq c
  · exact blk331 b hq c
  · exact blk332 b hq c
  · exact blk333 b hq c
  · exact blk334 b hq c
  · exact blk335 b hq c
  · exact blk336 b hq c
  · exact blk337 b hq c
  · exact blk338 b hq c
  · exact blk339 b hq c
  · exact blk340 b hq c
  · exact blk341 b hq c
  · exact blk342 b hq c
  · exact blk343 b hq c
  · exact blk344 b hq c
  · exact blk345 b hq c
  · exact blk346 b hq c
  · exact blk347 b hq c
  · exact blk348 b hq c
  · exact blk349 b hq c
  · exact blk350 b hq c
  · exact blk351 b hq c
  · exact blk352 b hq c
  · exact blk353 b hq c
  · exact blk354 b hq c
  · exact blk355 b hq c
  · exact blk356 b hq c
  · exact blk357 b hq c
  · exact blk358 b hq c
  · exact blk359 b hq c
  · exact blk360 b hq c
  · exact blk361 b hq c
  · exact blk362 b hq c
  · exact blk363 b hq c
  · exact blk364 b hq c
  · exact blk365 b hq c
  · exact blk366 b hq c
  · exact blk367 b hq c
  · exact blk368 b hq c
  · exact blk369 b hq c
  · exact blk370 b hq c
  · exact blk371 b hq c
  · exact blk372 b hq c
  · exact blk373 b hq c
  · exact blk374 b hq c
  · exact blk375 b hq c
  · exact blk376 b hq c
  · exact blk377 b hq c
  · exact blk378 b hq c
  · exact blk379 b hq c
  · exact blk380 b hq c
  · exact blk381 b hq c
  · exact blk382 b hq c
  · exact blk383 b hq c
  · exact blk384 b hq c
  · exact blk385 b hq c
  · exact blk386 b hq c
  · exact blk387 b hq c
  · exact blk388 b hq c
  · exact blk389 b hq c
  · exact blk390 b hq c
  · exact blk391 b hq c
  · exact blk392 b hq c
  · exact blk393 b hq c
  · exact blk394 b hq c
  · exact blk395 b hq c
  · exact blk396 b hq c
  · exact blk397 b hq c
  · exact blk398 b hq c
  · exact blk399 b hq c
  · exact blk400 b hq c
  · exact blk401 b hq c
  · exact blk402 b hq c
  · exact blk403 b hq c
  · exact blk404 b hq c
  · exact blk405 b hq c
  · exact blk406 b hq c
  · exact blk407 b hq c
  · exact blk408 b hq c
  · exact blk409 b hq c
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_10
  · exact blk410 b hq c
  · exact blk411 b hq c
  · exact blk412 b hq c
  · exact blk413 b hq c
  · exact blk414 b hq c
  · exact blk415 b hq c
  · exact blk416 b hq c
  · exact blk417 b hq c
  · exact blk418 b hq c
  · exact blk419 b hq c
  · exact blk420 b hq c
  · exact blk421 b hq c
  · exact blk422 b hq c
  · exact blk423 b hq c
  · exact blk424 b hq c
  · exact blk425 b hq c
  · exact blk426 b hq c
  · exact blk427 b hq c
  · exact blk428 b hq c
  · exact blk429 b hq c
  · exact blk430 b hq c
  · exact blk431 b hq c
  · exact blk432 b hq c
  · exact blk433 b hq c
  · exact blk434 b hq c
  · exact blk435 b hq c
  · exact blk436 b hq c
  · exact blk437 b hq c
  · exact blk438 b hq c
  · exact blk439 b hq c
  · exact blk440 b hq c
  · exact blk441 b hq c
  · exact blk442 b hq c
  · exact blk443 b hq c
  · exact blk444 b hq c
  · exact blk445 b hq c
  · exact blk446 b hq c
  · exact blk447 b hq c
  · exact blk448 b hq c
  · exact blk449 b hq c
  · exact blk450 b hq c
  · exact blk451 b hq c
  · exact blk452 b hq c
  · exact blk453 b hq c
  · exact blk454 b hq c
  · exact blk455 b hq c
  · exact blk456 b hq c
  · exact blk457 b hq c
  · exact blk458 b hq c
  · exact blk459 b hq c
  · exact blk460 b hq c
  · exact blk461 b hq c
  · exact blk462 b hq c
  · exact blk463 b hq c
  · exact blk464 b hq c
  · exact blk465 b hq c
  · exact blk466 b hq c
  · exact blk467 b hq c
  · exact blk468 b hq c
  · exact blk469 b hq c
  · exact blk470 b hq c
  · exact blk471 b hq c
  · exact blk472 b hq c
  · exact blk473 b hq c
  · exact blk474 b hq c
  · exact blk475 b hq c
  · exact blk476 b hq c
  · exact blk477 b hq c
  · exact blk478 b hq c
  · exact blk479 b hq c
  · exact blk480 b hq c
  · exact blk481 b hq c
  · exact blk482 b hq c
  · exact blk483 b hq c
  · exact blk484 b hq c
  · exact blk485 b hq c
  · exact blk486 b hq c
  · exact blk487 b hq c
  · exact blk488 b hq c
  · exact blk489 b hq c
  · exact blk490 b hq c
  · exact blk491 b hq c
  · exact blk492 b hq c
  · exact blk493 b hq c
  · exact blk494 b hq c
  · exact blk495 b hq c
  · exact blk496 b hq c
  · exact blk497 b hq c
  · exact blk498 b hq c
  · exact blk499 b hq c
  · exact blk500 b hq c
  · exact blk501 b hq c
  · exact blk502 b hq c
  · exact blk503 b hq c
  · exact blk504 b hq c
  · exact blk505 b hq c
  · exact blk506 b hq c
  · exact blk507 b hq c
  · exact blk508 b hq c
  · exact blk509 b hq c
  · exact blk510 b hq c
  · exact blk511 b hq c

private theorem wm__gh_jkivilin_580a85ed_10 : True := trivial

theorem add_none (x : F) : add x none = x := by cases x <;> rfl

theorem mul_none (x : F) : mul x none = none := by cases x <;> rfl

theorem scale (a : Fin 1023) (x y : F) : mul (some a) (add x y) = add (mul (some a) x) (mul (some a) y) := by
  cases x with
  | none => rfl
  | some i =>
    cases y with
    | none => rfl
    | some j =>
      show mul (some a) ((Z (j - i)).map (i + ·)) = (Z ((a + j) - (a + i))).map ((a + i) + ·)
      rw [add_sub_add_left_eq_sub]
      cases Z (j - i) with
      | none => rfl
      | some z => show some (a + (i + z)) = some (a + i + z); rw [add_assoc]

theorem add_comm' (x y : F) : add x y = add y x := by
  cases x with
  | none => exact (add_none y).symm
  | some i =>
    cases y with
    | none => rfl
    | some j =>
      have e1 : add (some i) (some j) = mul (some i) (add (some 0) (some (j - i))) := by
        rw [scale]
        show _ = add (some (i + 0)) (some (i + (j - i)))
        rw [add_zero, add_sub_cancel]
      have e2 : add (some j) (some i) = mul (some i) (add (some (j - i)) (some 0)) := by
        rw [scale]
        show _ = add (some (i + (j - i))) (some (i + 0))
        rw [add_zero, add_sub_cancel]
      rw [e1, e2, comm0]

theorem add_assoc' (x y z : F) : add (add x y) z = add x (add y z) := by
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      cases z with
      | none => rw [add_none, add_none]
      | some c =>
        have e1 : add (add (some a) (some b)) (some c) =
            mul (some a) (add (add (some 0) (some (b - a))) (some (c - a))) := by
          rw [scale, scale]
          show _ = add (add (some (a + 0)) (some (a + (b - a)))) (some (a + (c - a)))
          rw [add_zero, add_sub_cancel, add_sub_cancel]
        have e2 : add (some a) (add (some b) (some c)) =
            mul (some a) (add (some 0) (add (some (b - a)) (some (c - a)))) := by
          rw [scale, scale]
          show _ = add (some (a + 0)) (add (some (a + (b - a))) (some (a + (c - a))))
          rw [add_zero, add_sub_cancel, add_sub_cancel]
        rw [e1, e2, assoc0]

theorem mul_comm' (x y : F) : mul x y = mul y x := by
  cases x <;> cases y <;> try rfl
  rename_i i j
  show some (i + j) = some (j + i)
  rw [add_comm]

theorem mul_assoc' (x y z : F) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  rename_i i j l
  show some (i + j + l) = some (i + (j + l))
  rw [add_assoc]

theorem left_distrib' (x y z : F) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with
  | none => rfl
  | some a => exact scale a y z

instance : Zero F := ⟨none⟩
instance : Add F := ⟨add⟩
instance : Neg F := ⟨id⟩

instance : Field F where
  add := add
  add_assoc := add_assoc'
  zero := none
  zero_add := fun _ => rfl
  add_zero := add_none
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg := id
  neg_add_cancel := add_self'
  add_comm := add_comm'
  mul := mul
  left_distrib := left_distrib'
  right_distrib := fun x y z => by
    show mul (add x y) z = add (mul x z) (mul y z)
    rw [mul_comm', left_distrib', mul_comm' z x, mul_comm' z y]
  zero_mul := fun _ => rfl
  mul_zero := mul_none
  mul_assoc := mul_assoc'
  one := some 0
  one_mul := fun x => by
    cases x with
    | none => rfl
    | some i => show some (0 + i) = some i; rw [zero_add]
  mul_one := fun x => by
    cases x with
    | none => rfl
    | some i => show some (i + 0) = some i; rw [add_zero]
  mul_comm := mul_comm'
  inv := inv
  exists_pair_ne := ⟨none, some 0, by decide⟩
  mul_inv_cancel := fun x hx => by
    cases x with
    | none => exact absurd rfl hx
    | some i => show some (i + -i) = some 0; rw [add_neg_cancel]
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

theorem card_F : Fintype.card F = 2 ^ 10 := by
  rw [Fintype.card_option, Fintype.card_fin]; norm_num

theorem two_eq_zero : (2 : F) = 0 := by
  rw [← one_add_one_eq_two]
  exact add_self' (some 0)

instance : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two_eq_zero

end SP314.B10

/-!
# Multipliers that respect the bitwise product (cards e1e5d782adbc, 27718ce34332)

`K` is a commutative ring and `g ^ (n + 1) = 1`. A vector of `F_2^n` is given by its support `x : Finset (Fin n)`
and stands for the element `Φ x = ∑ i ∈ x, g ^ (i + 1)`; the bitwise product of `x` and `y` is `x ∩ y`.
`shift_works`: if position `k` is outside `x` and `y`, then multiplication by `g ^ (n - k)` sends
`Φ x`, `Φ y`, `Φ (x ∩ y)` to `Φ x'`, `Φ y'`, `Φ (x' ∩ y')` for the shifted supports `x'`, `y'`.
So the point `(x, y, x ∩ y)` of the product graph stays on the graph under this multiplier.
`multipliers_distinct`: for different `k` these multipliers are different and none is `1`, if the powers
`g^0, ..., g^n` are distinct. Hence at least `1 + #{k : k ∉ x ∪ y}` multipliers work for `(x, y)`.
-/

namespace SP319

open Finset
-- github.com/jkivilin/pequalnp-related-findings · e1e5d782adbc/sp319/normal10.lean · wm__gh_jkivilin_580a85ed_11

variable {K : Type*} [CommRing K]

/-- The element with support `x`. -/
def Phi (n : ℕ) (g : K) (x : Finset (Fin n)) : K := ∑ i ∈ x, g ^ (i.val + 1)

/-- The shift of positions caused by multiplication by `g ^ (n - k)`. -/
def sig (n : ℕ) (k i : Fin n) : Fin n :=
  if h : i.val < k.val then ⟨i.val + (n - k.val), by have := k.isLt; omega⟩
  else if h' : k.val < i.val then ⟨i.val - k.val - 1, by have := i.isLt; omega⟩
  else i

private theorem wm__gh_jkivilin_580a85ed_11 : True := trivial

theorem sig_pow (n : ℕ) (g : K) (hg : g ^ (n + 1) = 1) (k i : Fin n) (hik : i ≠ k) :
    g ^ (n - k.val) * g ^ (i.val + 1) = g ^ ((sig n k i).val + 1) := by
  have hk := k.isLt
  have hi := i.isLt
  unfold sig
  by_cases h : i.val < k.val
  · rw [dif_pos h, ← pow_add]
    congr 1
    show n - k.val + (i.val + 1) = i.val + (n - k.val) + 1
    omega
  · have h' : k.val < i.val := by
      rcases Nat.lt_or_ge k.val i.val with h1 | h1
      · exact h1
      · exact absurd (Fin.ext (by omega)) hik
    rw [dif_neg h, dif_pos h', ← pow_add]
    have e : n - k.val + (i.val + 1) = (n + 1) + (i.val - k.val - 1 + 1) := by omega
    show g ^ (n - k.val + (i.val + 1)) = g ^ (i.val - k.val - 1 + 1)
    rw [e, pow_add, hg, one_mul]

theorem sig_inj (n : ℕ) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s) : Set.InjOn (sig n k) (s : Set (Fin n)) := by
  intro i hi j hj hij
  have hik : i ≠ k := fun h => hk (h ▸ hi)
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have hkl := k.isLt
  have hil := i.isLt
  have hjl := j.isLt
  have hv := congrArg Fin.val hij
  unfold sig at hv
  have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  apply Fin.ext
  by_cases h1 : i.val < k.val <;> by_cases h2 : j.val < k.val
  · rw [dif_pos h1, dif_pos h2] at hv
    simp only at hv
    omega
  · have h2' : k.val < j.val := by omega
    rw [dif_pos h1, dif_neg h2, dif_pos h2'] at hv
    simp only at hv
    omega
  · have h1' : k.val < i.val := by omega
    rw [dif_neg h1, dif_pos h1', dif_pos h2] at hv
    simp only at hv
    omega
  · have h1' : k.val < i.val := by omega
    have h2' : k.val < j.val := by omega
    rw [dif_neg h1, dif_pos h1', dif_neg h2, dif_pos h2'] at hv
    simp only at hv
    omega

theorem mul_Phi (n : ℕ) (g : K) (hg : g ^ (n + 1) = 1) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s) :
    g ^ (n - k.val) * Phi n g s = Phi n g (s.image (sig n k)) := by
  unfold Phi
  rw [Finset.sum_image (sig_inj n k s hk), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact sig_pow n g hg k i (fun h => hk (h ▸ hi))

/-- **The multiplier `g ^ (n - k)` respects the bitwise product at every point with a zero at position `k` in
both coordinates.** -/
theorem shift_works (n : ℕ) (g : K) (hg : g ^ (n + 1) = 1) (x y : Finset (Fin n)) (k : Fin n)
    (hkx : k ∉ x) (hky : k ∉ y) :
    ∃ x' y' : Finset (Fin n),
      g ^ (n - k.val) * Phi n g x = Phi n g x' ∧ g ^ (n - k.val) * Phi n g y = Phi n g y' ∧
      g ^ (n - k.val) * Phi n g (x ∩ y) = Phi n g (x' ∩ y') := by
  classical
  refine ⟨x.image (sig n k), y.image (sig n k), mul_Phi n g hg k x hkx, mul_Phi n g hg k y hky, ?_⟩
  have hkxy : k ∉ x ∪ y := by
    rw [Finset.mem_union]; exact fun h => h.elim hkx hky
  have hinj : Set.InjOn (sig n k) (↑(x ∪ y) : Set (Fin n)) := sig_inj n k (x ∪ y) hkxy
  rw [← Finset.image_inter_of_injOn x y (by rwa [Finset.coe_union] at hinj)]
  exact mul_Phi n g hg k (x ∩ y) (fun h => hkx (Finset.mem_inter.mp h).1)

/-- The multipliers are pairwise different and different from `1` when `g^0, ..., g^n` are distinct. -/
theorem multipliers_distinct (n : ℕ) (g : K) (hd : ∀ i j : ℕ, i ≤ n → j ≤ n → g ^ i = g ^ j → i = j) :
    Function.Injective (fun k : Fin n => g ^ (n - k.val)) ∧ ∀ k : Fin n, g ^ (n - k.val) ≠ 1 := by
  refine ⟨fun k l h => ?_, fun k h => ?_⟩
  · have := hd (n - k.val) (n - l.val) (Nat.sub_le _ _) (Nat.sub_le _ _) h
    have hk := k.isLt
    have hl := l.isLt
    exact Fin.ext (by omega)
  · have := hd (n - k.val) 0 (Nat.sub_le _ _) (Nat.zero_le _) (by rw [h, pow_zero])
    have hk := k.isLt
    omega

end SP319

/-!
# At least `1 + #zeros` multipliers at every point, from a normal-type basis
-/

namespace SP319

open Finset

variable {K : Type*} [CommRing K]

/-- `a` keeps the point with supports `x`, `y` on the product graph (in the coordinates given by `g`). -/
def Works (n : ℕ) (g : K) (x y : Finset (Fin n)) (a : K) : Prop :=
  ∃ x' y' : Finset (Fin n), a * Phi n g x = Phi n g x' ∧ a * Phi n g y = Phi n g y' ∧
    a * Phi n g (x ∩ y) = Phi n g (x' ∩ y')

/-- The properties of `g` that are needed: order dividing `n + 1`, the elements `g, ..., g^n` independent over
`F_2` (no nonempty subset sums to zero), and `g^0, ..., g^n` distinct. -/
def Good (n : ℕ) (g : K) : Prop :=
  g ^ (n + 1) = 1 ∧ (∀ s : Finset (Fin n), s.Nonempty → Phi n g s ≠ 0) ∧
    ∀ i j : ℕ, i ≤ n → j ≤ n → g ^ i = g ^ j → i = j

/-- **Count.** For a good `g` and every point `(x, y)` there are at least `1 + #{k : k ∉ x ∪ y}` different
multipliers that keep the point on the graph. -/
theorem normal_count [DecidableEq K] (n : ℕ) (g : K) (hg : Good n g) (x y : Finset (Fin n)) (h1' : g ^ (n + 1) = 1 := hg.1) :
    ∃ A : Finset K, (∀ a ∈ A, IsUnit a ∧ Works n g x y a) ∧ 1 + (Finset.univ \ (x ∪ y)).card ≤ A.card := by
  have hu : IsUnit g := IsUnit.of_mul_eq_one (g ^ n) (by rw [← pow_succ', h1'])
  obtain ⟨h1, -, h3⟩ := hg
  obtain ⟨hinj, hne⟩ := multipliers_distinct n g h3
  let Z : Finset (Fin n) := Finset.univ \ (x ∪ y)
  let A0 : Finset K := Z.image fun k : Fin n => g ^ (n - k.val)
  have hA0 : A0.card = Z.card := Finset.card_image_of_injective _ hinj
  have h1A : (1 : K) ∉ A0 := by
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    exact hne k hk
  refine ⟨insert 1 A0, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨isUnit_one, x, y, one_mul _, one_mul _, one_mul _⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      have hk' : k ∉ x ∪ y := (Finset.mem_sdiff.mp hk).2
      rw [Finset.mem_union] at hk'
      exact ⟨hu.pow _, shift_works n g h1 x y k (fun h => hk' (Or.inl h)) (fun h => hk' (Or.inr h))⟩
  · rw [Finset.card_insert_of_notMem h1A, hA0]
    show 1 + Z.card ≤ Z.card + 1
    omega

/-- `Good` passes through an injective ring homomorphism. -/
theorem good_map {L : Type*} [CommRing L] (e : K →+* L) (he : Function.Injective e) (n : ℕ) (g : K)
    (hg : Good n g) : Good n (e g) := by
  obtain ⟨h1, h2, h3⟩ := hg
  have hP : ∀ s : Finset (Fin n), Phi n (e g) s = e (Phi n g s) := by
    intro s
    unfold Phi
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_pow e g _).symm
  refine ⟨by rw [← map_pow, h1, map_one], fun s hs h => h2 s hs ?_, fun i j hi hj h => h3 i j hi hj ?_⟩
  · rw [hP] at h
    exact he (by rw [h, map_zero])
  · rw [← map_pow, ← map_pow] at h
    exact he h

end SP319

/-!
# The normal-basis count for every field with 1024 elements
-/

namespace SP319

/-- An element of order 11 in the model field. -/
def g10 : SP314.B10.F := some 93

set_option maxRecDepth 100000 in
theorem g10_pow : g10 ^ (10 + 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem g10_indep : ∀ s : Finset (Fin 10), s.Nonempty → Phi 10 g10 s ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem g10_distinct : ∀ i : Fin 11, ∀ j : Fin 11, g10 ^ i.val = g10 ^ j.val → i = j := by decide +kernel

theorem good10 : Good 10 g10 :=
  ⟨g10_pow, g10_indep, fun i j hi hj h => by
    have := g10_distinct ⟨i, by omega⟩ ⟨j, by omega⟩ h
    exact congrArg Fin.val this⟩

/-- **Every field with `2^10` elements.** There is `g` with `g^11 = 1` such that `g, g^2, ..., g^10` are
independent over `F_2`, and in these coordinates every point `(x, y)` of the product graph is kept on the
graph by at least `1 + #{k : x_k = y_k = 0}` nonzero multipliers. -/
theorem normal10 (K : Type) [Field K] [Fintype K] [DecidableEq K] (hK : Fintype.card K = 2 ^ 10) :
    ∃ g : K, Good 10 g ∧ ∀ x y : Finset (Fin 10), ∃ A : Finset K,
      (∀ a ∈ A, a ≠ 0 ∧ Works 10 g x y a) ∧ 1 + (Finset.univ \ (x ∪ y)).card ≤ A.card := by
  have e : SP314.B10.F ≃+* K := FiniteField.ringEquivOfCardEq (SP314.B10.card_F.trans hK.symm)
  have hg : Good 10 (e g10) := good_map (e : SP314.B10.F →+* K) e.injective 10 g10 good10
  refine ⟨e g10, hg, fun x y => ?_⟩
  obtain ⟨A, hA, hc⟩ := normal_count 10 (e g10) hg x y
  exact ⟨A, fun a ha => ⟨(hA a ha).1.ne_zero, (hA a ha).2⟩, hc⟩

end SP319

-- End of e1e5d782adbc/sp319/normal10.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_580a85ed
