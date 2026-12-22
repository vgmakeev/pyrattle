"""AnTT definitions. Each blank-line-separated block declares one replay goal."""

_RULES = """-- Pure scalar IR with contract calls, evaluation, WP and soundness
data {code} : Type 0 → Type 1 where
  done : {{R : Type 0}} → R → {code} R
  branch : {{R : Type 0}} → Bool → {code} R → {code} R → {code} R
  assign : {{R : Type 0}} → ℤ → (ℤ → {code} R) → {code} R
  check : {{R : Type 0}} → Type 0 → {code} R → {code} R
  call : {{R : Type 0}} → (A : Type 0) → A → Type 0 → (A → Type 0) → (A → {code} R) → {code} R{loop}{operations}

abbrev {run} : {implicit} → {code} R → R
{run} (done x) = x
{run} (branch b t f) = cond b ({run} t) ({run} f)
{run} (assign x k) = {run} (k x)
{run} (check a k) = {run} k
{run} (call A v pre post k) = {run} (k v){eval_loop}{eval_ops}

abbrev {wp} : {implicit} → {code} R → (R → Type 0) → Type 0
{wp} (done x) p = p x
{wp} (branch b t f) p = (b ≡ true → {wp} t p) × (b ≡ false → {wp} f p)
{wp} (assign x k) p = {wp} (k x) p
{wp} (check a k) p = a × (a → {wp} k p)
{wp} (call A v pre post k) p = pre × (pre → post v) × ((r : A) → post r → {wp} (k r) p){wp_loop}{wp_ops}

{sound} : {implicit} → (c : {code} R) (p : R → Type 0) → {wp} c p → p ({run} c)
{sound} (done x) p h = h
{sound} (branch true t f) p h = {sound} t p (h.0 refl)
{sound} (branch false t f) p h = {sound} f p (h.1 refl)
{sound} (assign x k) p h = {sound} (k x) p h
{sound} (check a k) p h = {sound} k p (h.1 h.0)
{sound} (call A v pre post k) p h = {sound} (k v) p (h.2 v (h.1 h.0)){prove_loop}{prove_ops}"""

_INDUCTION = """{split} : (S : Type 0) (b : Bool) (x y : S) (p : S → Type 0) → (b ≡ true → p x) → (b ≡ false → p y) → p (cond b x y)
{split} S true x y p f g = f refl
{split} S false x y p f g = g refl

abbrev {drive} : (S : Type 0) → ℕ → S → (S → Bool) → (S → S) → S
{drive} S zero s b step = s
{drive} S (suc n) s b step = cond (b s) ({drive} S n (step s) b step) s

{stop} : (b : Bool) (r : ℤ) → r ≤ of_nat 0 → (b ≡ true → of_nat 0 < r) → b ≡ false
{stop} false r lim h = refl
{stop} true r lim h =
  let pos : of_nat 0 < r = h refl in
  let impossible : (of_nat 0) ≢ (of_nat 0) = omega linear in
  absurd (impossible refl)

{bound} : (n : ℕ) (r t : ℤ) → r ≤ of_nat (suc n) → t < r → of_nat (suc n) ≡ of_nat n + (of_nat 1) → t ≤ of_nat n
{bound} n r t lim dec e = omega linear

{init} : (r : ℤ) → of_nat (up r) ≡ r → r ≤ of_nat (up r)
{init} r eq = omega linear

{induct} : (S : Type 0) (n : ℕ) (s : S) (b : S → Bool) (step : S → S) (inv : S → Type 0) (m : S → ℤ) (q : S → Type 0) →
  inv s → m s ≤ of_nat n →
  ((u : S) → inv u → b u ≡ true → of_nat 0 < m u) →
  ((u : S) → inv u → b u ≡ true → inv (step u) × (m (step u) < m u)) →
  ((u : S) → inv u → b u ≡ false → q u) → q ({drive} S n s b step)
{induct} S zero s b step inv m q h lim pos keep exit = exit s h ({stop} (b s) (m s) lim (pos s h))
{induct} S (suc n) s b step inv m q h lim pos keep exit =
  {split} S (b s) ({drive} S n (step s) b step) s q
    (λ yes. {induct} S n (step s) b step inv m q (keep s h yes).0
      ({bound} n (m s) (m (step s)) lim (keep s h yes).1 (of_nat-suc n)) pos keep exit)
    (λ no. exit s h no)"""

_LOOP = """
  while : {{R : Type 0}} → (S : Type 0) → S → (S → Bool) → (S → {code} S) → (S → Type 0) → (S → ℤ) → (S → {code} R) → {code} R"""
_EVAL = """
{run} (while S s b step inv m k) = {run} (k ({drive} S (up (m s)) s b (λ u. {run} (step u))))"""
_WP = """
{wp} (while S s b step inv m k) p =
  inv s × ((u : S) → inv u → of_nat 0 ≤ m u) ×
  ((u : S) → inv u → b u ≡ true → of_nat 0 < m u) ×
  ((u : S) → inv u → b u ≡ true → {wp} (step u) (λ z. inv z × (m z < m u))) ×
  ((u : S) → inv u → b u ≡ false → {wp} (k u) p)"""
_SOUND = """
{sound} (while S s b step inv m k) p h =
  {induct} S (up (m s)) s b (λ u. {run} (step u)) inv m (λ u. p ({run} (k u))) h.0
    ({init} (m s) (of_nat-up (h.1 s h.0))) h.2
    (λ u hu yes. {sound} (step u) (λ z. inv z × (m z < m u)) (h.3 u hu yes))
    (λ u hu no. {sound} (k u) p (h.4 u hu no))"""


# native.Int.Div uses native.Nat and its native.DivMod bridge.
DIV_IMPORTS = "from native.Int use ◌/◌, ◌%◌, division, mul-div-add-mod, mod_nonneg, mod-lt-abs, abs_of_nonneg"

_DIVISION = """-- Euclidean division agrees with Python for every positive divisor.
{div_laws} : (a b : ℤ) → of_nat 0 < b →
  (of_nat 0 ≤ a % b) × (a % b < b) × (b * (a / b) + a % b ≡ a)
{div_laws} a b pos =
  (mod_nonneg a (omega linear),
    omega (linear, mod-lt-abs a {{b = b}} (omega linear), abs_of_nonneg {{a = b}} (omega linear)),
    mul-div-add-mod a b)"""

HEAP_IMPORTS = """from Prim.Native.Nat use ◌-◌ as ◌-ₙ◌, ◌<◌ as ◌<ₙ◌, ◌≤◌ as ◌≤ₙ◌
from native.Int use down, one_part
from std.Path use ap
from std.List use List, [], ◌∷◌, ◌++◌
from native.List use length, get_or, get_elem?, get_elem?-eq-get_or, get_or-set_same, get_or-set-ne, set, take, drop, lengths, elements
from std.Option use Option, none, some"""

_HEAP = """-- Heap addresses are shared by aliases. A store changes one cell.
abbrev {heap} : Type 0
{heap} = ℕ → List ℤ

abbrev {put} : {heap} → ℕ → List ℤ → {heap}
{put} s zero xs zero = xs
{put} s zero xs (suc j) = s (suc j)
{put} s (suc i) xs zero = s zero
{put} s (suc i) xs (suc j) = {put} (λ k. s (suc k)) i xs j

abbrev {index} : ℕ → Bool → ℕ → ℕ
{index} n false i = i
{index} n true i = n -ₙ i

abbrev {valid} : ℕ → Bool → ℕ → Type 0
{valid} n false i = i <ₙ n
{valid} n true i = (0 <ₙ i) × (i ≤ₙ n)

{in_range} : (n : ℕ) (b : Bool) (i : ℕ) → {valid} n b i → {index} n b i <ₙ n
{in_range} n false i h = h
{in_range} n true i h = omega

{last} : (n : ℕ) → 0 <ₙ n → n -ₙ 1 <ₙ n
{last} n h = omega

abbrev {erase} : List ℤ → ℕ → List ℤ
{erase} xs i = take i xs ++ drop (suc i) xs

abbrev {present} : Option ℤ → ℤ
{present} none = of_nat 0
{present} (some x) = of_nat 1

abbrev {value} : Option ℤ → ℤ
{value} none = of_nat 0
{value} (some x) = x

abbrev {cell} : Option ℤ → List ℤ
{cell} none = []
{cell} (some x) = x ∷ []"""

_OPS = """
  alias : {{R : Type 0}} → ℕ → (ℕ → {code} R) → {code} R
  alloc : {{R : Type 0}} → {heap} → ℕ → List ℤ → ({heap} → {code} R) → {code} R
  push : {{R : Type 0}} → {heap} → ℕ → ℤ → ({heap} → {code} R) → {code} R
  remove : {{R : Type 0}} → {heap} → ℕ → Bool → ℕ → (ℤ → {heap} → {code} R) → {code} R
  pop : {{R : Type 0}} → {heap} → ℕ → (ℤ → {heap} → {code} R) → {code} R
  load : {{R : Type 0}} → {heap} → ℕ → Bool → ℕ → (ℤ → {code} R) → {code} R
  store : {{R : Type 0}} → {heap} → ℕ → Bool → ℕ → ℤ → ({heap} → {code} R) → {code} R
  optional : {{R : Type 0}} → Option ℤ → {code} R → (ℤ → {code} R) → {code} R
  pcall : {{R : Type 0}} → (A : Type 0) → Option A → Type 0 → (A → Type 0) → {code} R → (A → {code} R) → {code} R"""

_EVAL_OPS = """
{run} (alias a k) = {run} (k a)
{run} (alloc s a xs k) = {run} (k ({put} s a xs))
{run} (push s a x k) = {run} (k ({put} s a (s a ++ (x ∷ []))))
{run} (remove s a b i k) =
  {run} (k (get_or (s a) ({index} (length (s a)) b i) (of_nat 0))
    ({put} s a ({erase} (s a) ({index} (length (s a)) b i))))
{run} (pop s a k) = {run} (k (get_or (s a) (length (s a) -ₙ 1) (of_nat 0)) ({put} s a (take (length (s a) -ₙ 1) (s a))))
{run} (load s a b i k) = {run} (k (get_or (s a) ({index} (length (s a)) b i) (of_nat 0)))
{run} (store s a b i x k) = {run} (k ({put} s a (set (s a) ({index} (length (s a)) b i) x)))
{run} (optional none t f) = {run} t
{run} (optional (some x) t f) = {run} (f x)
{run} (pcall A none pre post fail k) = {run} fail
{run} (pcall A (some x) pre post fail k) = {run} (k x)"""

_WP_OPS = """
{wp} (alias a k) p = {wp} (k a) p
{wp} (alloc s a xs k) p = {wp} (k ({put} s a xs)) p
{wp} (push s a x k) p = {wp} (k ({put} s a (s a ++ (x ∷ [])))) p
{wp} (remove s a b i k) p = {valid} (length (s a)) b i ×
  ((j : ℕ) → j ≡ {index} (length (s a)) b i → j <ₙ length (s a) →
    {wp} (k (get_or (s a) j (of_nat 0)) ({put} s a ({erase} (s a) j))) p)
{wp} (pop s a k) p = (0 <ₙ length (s a)) ×
  (get_elem? (s a) (length (s a) -ₙ 1) ≡ some (get_or (s a) (length (s a) -ₙ 1) (of_nat 0)) →
   {wp} (k (get_or (s a) (length (s a) -ₙ 1) (of_nat 0)) ({put} s a (take (length (s a) -ₙ 1) (s a)))) p)
{wp} (load s a b i k) p = {valid} (length (s a)) b i ×
  (get_elem? (s a) ({index} (length (s a)) b i) ≡ some (get_or (s a) ({index} (length (s a)) b i) (of_nat 0)) →
   {wp} (k (get_or (s a) ({index} (length (s a)) b i) (of_nat 0))) p)
{wp} (store s a b i x k) p = {valid} (length (s a)) b i ×
  (get_elem? (s a) ({index} (length (s a)) b i) ≡ some (get_or (s a) ({index} (length (s a)) b i) (of_nat 0)) →
   get_or (set (s a) ({index} (length (s a)) b i) x) ({index} (length (s a)) b i) (of_nat 0) ≡ x →
   ((j : ℕ) → {index} (length (s a)) b i ≢ j →
     get_or (set (s a) ({index} (length (s a)) b i) x) j (of_nat 0) ≡ get_or (s a) j (of_nat 0)) →
   {wp} (k ({put} s a (set (s a) ({index} (length (s a)) b i) x))) p)
{wp} (optional none t f) p = {wp} t p
{wp} (optional (some x) t f) p = {wp} (f x) p
{wp} (pcall A v pre post fail k) p =
  pre × (pre → (x : A) → v ≡ some x → post x) × (v ≡ none → {wp} fail p) × ((x : A) → post x → {wp} (k x) p)"""

_SOUND_OPS = """
{sound} (alias a k) p h = {sound} (k a) p h
{sound} (alloc s a xs k) p h = {sound} (k ({put} s a xs)) p h
{sound} (push s a x k) p h = {sound} (k ({put} s a (s a ++ (x ∷ [])))) p h
{sound} (remove s a b i k) p h =
  {sound} (k (get_or (s a) ({index} (length (s a)) b i) (of_nat 0))
    ({put} s a ({erase} (s a) ({index} (length (s a)) b i)))) p
    (h.1 _ refl ({in_range} (length (s a)) b i h.0))
{sound} (pop s a k) p h =
  {sound} (k (get_or (s a) (length (s a) -ₙ 1) (of_nat 0)) ({put} s a (take (length (s a) -ₙ 1) (s a)))) p
    (h.1 (get_elem?-eq-get_or (s a) (of_nat 0) ({last} (length (s a)) h.0)))
{sound} (load s a b i k) p h =
  {sound} (k (get_or (s a) ({index} (length (s a)) b i) (of_nat 0))) p
    (h.1 (get_elem?-eq-get_or (s a) (of_nat 0) ({in_range} (length (s a)) b i h.0)))
{sound} (store s a b i x k) p h =
  {sound} (k ({put} s a (set (s a) ({index} (length (s a)) b i) x))) p
    (h.1 (get_elem?-eq-get_or (s a) (of_nat 0) ({in_range} (length (s a)) b i h.0))
         (get_or-set_same (s a) ({index} (length (s a)) b i) x (of_nat 0) ({in_range} (length (s a)) b i h.0))
         (λ j. get_or-set-ne (s a) ({index} (length (s a)) b i) j x (of_nat 0)))
{sound} (optional none t f) p h = {sound} t p h
{sound} (optional (some x) t f) p h = {sound} (f x) p h
{sound} (pcall A none pre post fail k) p h = {sound} fail p (h.2 refl)
{sound} (pcall A (some x) pre post fail k) p h = {sound} (k x) p (h.3 x (h.1 h.0 x refl))"""


_LAWS = """-- Same address, distinct addresses, and append through an alias
{read_back} : (s : {heap}) (a : ℕ) (xs : List ℤ) → {put} s a xs a ≡ xs
{read_back} s zero xs = refl
{read_back} s (suc i) xs = {read_back} (λ j. s (suc j)) i xs

{frame} : (s : {heap}) (a : ℕ) (xs : List ℤ) (b : ℕ) → a ≢ b → {put} s a xs b ≡ s b
{frame} s zero xs zero h = absurd (h refl)
{frame} s zero xs (suc j) h = refl
{frame} s (suc i) xs zero h = refl
{frame} s (suc i) xs (suc j) h = {frame} (λ k. s (suc k)) i xs j (λ e. h (ap suc e))

{pushed} : (s : {heap}) (a : ℕ) (x : ℤ) →
  (length ({run} (alias a (λ b. push s b x (λ u. done u))) a) ≡ suc (length (s a))) ×
  (get_or ({run} (alias a (λ b. push s b x (λ u. done u))) a) (length ({run} (alias a (λ b. push s b x (λ u. done u))) a) -ₙ 1) (of_nat 0) ≡ x)
{pushed} s a x = rw {read_back} (omega lengths, grind (lengths, elements))"""


_RECURSION = """-- Recursion on a natural budget. At zero the body still runs,
-- but a call would give a smaller nonnegative measure.
abbrev {recur} : (S : Type 0) → ℕ → (S → (S → ℤ) → {code} ℤ) → S → ℤ
{recur} S zero body x = {run} (body x (λ y. of_nat 0))
{recur} S (suc n) body x = {run} (body x (λ y. {recur} S n body y))

{rec_bound} : (S : Type 0) (n : ℕ) (body : S → (S → ℤ) → {code} ℤ)
  (pre : S → Type 0) (post : S → ℤ → Type 0) (m : S → ℤ) →
  ((x : S) → pre x → of_nat 0 ≤ m x) →
  ((x : S) → pre x → (f : S → ℤ) → ((y : S) → pre y → m y < m x → post y (f y)) →
    {wp} (body x f) (post x)) →
  (x : S) → pre x → m x ≤ of_nat n → post x ({recur} S n body x)
{rec_bound} S zero body pre post m pos checkbody x hx lim =
  {sound} (body x (λ y. of_nat 0)) (post x)
    (checkbody x hx (λ y. of_nat 0) (λ y hy dec.
      let nonneg : of_nat 0 ≤ m y = pos y hy in
      let impossible : of_nat 0 ≢ of_nat 0 = omega linear in
      absurd (impossible refl)))
{rec_bound} S (suc n) body pre post m pos checkbody x hx lim =
  {sound} (body x (λ y. {recur} S n body y)) (post x)
    (checkbody x hx (λ y. {recur} S n body y) (λ y hy dec.
      {rec_bound} S n body pre post m pos checkbody y hy
        ({bound} n (m x) (m y) lim dec (of_nat-suc n))))

{total} : (S : Type 0) (body : S → (S → ℤ) → {code} ℤ)
  (pre : S → Type 0) (post : S → ℤ → Type 0) (m : S → ℤ) →
  ((x : S) → pre x → of_nat 0 ≤ m x) →
  ((x : S) → pre x → (f : S → ℤ) → ((y : S) → pre y → m y < m x → post y (f y)) →
    {wp} (body x f) (post x)) →
  (x : S) → pre x → post x ({recur} S (up (m x)) body x)
{total} S body pre post m pos checkbody x hx =
  {rec_bound} S (up (m x)) body pre post m pos checkbody x hx
    ({init} (m x) (of_nat-up (pos x hx)))"""


def rules(
    first: int,
    loops: bool,
    heap: bool = False,
    recursion: bool = False,
    division: bool = False,
):
    loops = loops or recursion
    keys = []
    if loops:
        keys.extend(["split", "drive", "stop", "bound", "init", "induct"])
    if heap:
        keys.extend(
            [
                "heap",
                "put",
                "index",
                "valid",
                "in_range",
                "last",
                "erase",
                "present",
                "value",
                "cell",
            ]
        )
    keys.extend(["code", "run", "wp", "sound"])
    if heap:
        keys.extend(["read_back", "frame", "pushed"])
    if recursion:
        keys.extend(["recur", "rec_bound", "total"])
    if division:
        keys.append("div_laws")
    names = {key: f"goal{first + i}" for i, key in enumerate(keys)}
    fields = {
        "loop": _LOOP if loops else "",
        "eval_loop": _EVAL if loops else "",
        "wp_loop": _WP if loops else "",
        "prove_loop": _SOUND if loops else "",
        "operations": _OPS if heap else "",
        "eval_ops": _EVAL_OPS if heap else "",
        "wp_ops": _WP_OPS if heap else "",
        "prove_ops": _SOUND_OPS if heap else "",
    }
    blocks = _INDUCTION.format(**names).split("\n\n") if loops else []
    if heap:
        blocks.extend(_HEAP.format(**names).split("\n\n"))
    blocks.extend(
        _RULES.format(
            **names,
            implicit="{R : Type 0}",
            **{k: v.format(**names) for k, v in fields.items()},
        ).split("\n\n")
    )
    if heap:
        blocks.extend(_LAWS.format(**names).split("\n\n"))
    if recursion:
        blocks.extend(_RECURSION.format(**names).split("\n\n"))
    if division:
        blocks.append(_DIVISION.format(**names))
    return blocks, names
