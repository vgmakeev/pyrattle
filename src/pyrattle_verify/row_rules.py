"""Generic folds over whole rows. Updates preserve predicates on the same row."""

RULES = """abbrev {total} : (T : Type 0) → (T → ℤ) → List T → ℤ
{total} T f [] = of_nat 0
{total} T f (x ∷ xs) = f x + {total} T f xs

abbrev {each} : (T : Type 0) → (T → Type 0) → List T → Type 0
{each} T p [] = true ≡ true
{each} T p (x ∷ xs) = p x × {each} T p xs

{append} : (T : Type 0) (f : T → ℤ) (xs : List T) (v : T) → {total} T f (xs ++ (v ∷ [])) ≡ {total} T f xs + f v
{append} T f [] v =
  let a : {total} T f ([] ++ (v ∷ [])) ≡ f v + of_nat 0 = refl in
  let b : {total} T f [] ≡ of_nat 0 = refl in
  omega (linear,a,b)
{append} T f (x ∷ xs) v =
  let a : {total} T f ((x ∷ xs) ++ (v ∷ [])) ≡ f x + {total} T f (xs ++ (v ∷ [])) = refl in
  let b : {total} T f (x ∷ xs) ≡ f x + {total} T f xs = refl in
  omega (linear,a,b,{append} T f xs v)

{replace} : (T : Type 0) (f : T → ℤ) (xs : List T) (i : ℕ) (v d : T) → i <ₙ length xs → {total} T f (set xs i v) ≡ {total} T f xs - f (get_or xs i d) + f v
{replace} T f [] i v d h = omega (linear,lengths)
{replace} T f (x ∷ xs) zero v d h =
  let a : {total} T f (set (x ∷ xs) zero v) ≡ f v + {total} T f xs = refl in
  let b : {total} T f (x ∷ xs) ≡ f x + {total} T f xs = refl in
  let c : f (get_or (x ∷ xs) zero d) ≡ f x = refl in
  omega (linear,a,b,c)
{replace} T f (x ∷ xs) (suc i) v d h =
  let a : {total} T f (set (x ∷ xs) (suc i) v) ≡ f x + {total} T f (set xs i v) = refl in
  let b : {total} T f (x ∷ xs) ≡ f x + {total} T f xs = refl in
  let c : f (get_or (x ∷ xs) (suc i) d) ≡ f (get_or xs i d) = refl in
  omega (linear,a,b,c,{replace} T f xs i v d (omega lengths))

{preserve} : (T : Type 0) (p q : T → Type 0) → ((v : T) → p v → q v) → (xs : List T) → {each} T p xs → {each} T q xs
{preserve} T p q g [] h = refl
{preserve} T p q g (x ∷ xs) h = (g x h.0, {preserve} T p q g xs h.1)

{grow} : (T : Type 0) (p : T → Type 0) (xs : List T) (v : T) → {each} T p xs → p v → {each} T p (xs ++ (v ∷ []))
{grow} T p [] v h u = (u, refl)
{grow} T p (x ∷ xs) v h u = (h.0, {grow} T p xs v h.1 u)

{store} : (T : Type 0) (p : T → Type 0) (xs : List T) (i : ℕ) (v : T) → {each} T p xs → p v → {each} T p (set xs i v)
{store} T p [] i v h u = refl
{store} T p (x ∷ xs) zero v h u = (u,h.1)
{store} T p (x ∷ xs) (suc i) v h u = (h.0,{store} T p xs i v h.1 u)

{positive} : (T : Type 0) (f : T → ℤ) (p : T → Type 0) → ((x : T) → p x → of_nat 0 ≤ f x) → (xs : List T) → {each} T p xs → of_nat 0 ≤ {total} T f xs
{positive} T f p g [] h = omega linear
{positive} T f p g (x ∷ xs) h =
  let a : {total} T f (x ∷ xs) ≡ f x + {total} T f xs = refl in
  omega (linear,a,g x h.0,{positive} T f p g xs h.1)"""


def helpers(first):
    keys = [
        "total",
        "each",
        "append",
        "replace",
        "preserve",
        "grow",
        "store",
        "positive",
    ]
    names = {k: f"goal{first + i}" for i, k in enumerate(keys)}
    return RULES.format(**names).split("\n\n"), names
