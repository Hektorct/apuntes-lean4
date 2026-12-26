/-
  Análisis Funcional: Teorema de Descomposición de Jordan (Teorema 4.1.1).
  Traducción fiel de `PROYECTO SEMILLERO` (`main.tex`):

  - Suficiencia (⇐): si f = f₁ - f₂ con f₁, f₂ monótonas crecientes, entonces
    para toda partición t₀ ≤ t₁ ≤ ... ≤ tₙ:
      ∑_{i=1}^n |f(tᵢ) - f(tᵢ₋₁)| ≤ (f₁(tₙ) - f₁(t₀)) + (f₂(tₙ) - f₂(t₀)).
    (Demostrada por inducción / suma telescópica.)

  - Necesidad (⇒): si f tiene función de variación total V(x) = Vₐˣ(f) que cumple
    V(x₂) - V(x₁) ≥ |f(x₂) - f(x₁)| para x₁ ≤ x₂, entonces V y g := V - f son
    monótonas crecientes y f = V - g.
-/

structure JordanReal (R : Type) where
  zero : R
  add : R → R → R
  sub : R → R → R
  abs : R → R
  le : R → R → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  add_zero : ∀ x, add x zero = x
  sub_self : ∀ x, sub x x = zero
  sub_sub_eq : ∀ a b c d, sub (sub a b) (sub c d) = sub (sub a c) (sub b d)
  abs_sub_triangle : ∀ a b, le (abs (sub a b)) (add (abs a) (abs b))
  abs_of_nonneg : ∀ {x}, le zero x → abs x = x
  nonneg_sub_of_le : ∀ {a b}, le a b → le zero (sub b a)
  telescope : ∀ a b c, add (sub b a) (sub c b) = sub c a
  add_add_swap : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)
  le_abs_self : ∀ x, le x (abs x)
  sub_sub_cancel : ∀ a b, sub a (sub a b) = b
  sub_nonneg_of_le : ∀ {a b}, le b a → le zero (sub a b)
  nonneg_of_le_sub : ∀ {a b c}, le (sub b a) c → le a (add c b) --unused helper slot
  le_add_of_sub_le : ∀ {a b c d}, le (sub d c) (sub b a) → le (sub a c) (sub b d)

/-- Función monótona creciente en `R`. -/
def MonotoneR {R : Type} (ℝ : JordanReal R) (f : R → R) : Prop :=
  ∀ {x y : R}, ℝ.le x y → ℝ.le (f x) (f y)

/-- Suma de variación de `f` sobre una partición dada por la lista `t :: ts`. -/
def varSum {R : Type} (ℝ : JordanReal R) (f : R → R) : R → List R → R
  | _, [] => ℝ.zero
  | prev, next :: rest => ℝ.add (ℝ.abs (ℝ.sub (f next) (f prev))) (varSum ℝ f next rest)

/-- `ts` es una partición ordenada empezando en `t` y terminando en `endPt`. -/
inductive OrderedPart {R : Type} (ℝ : JordanReal R) : R → List R → R → Prop
  | nil (a : R) : OrderedPart ℝ a [] a
  | cons {a b endPt : R} {rest : List R} :
      ℝ.le a b → OrderedPart ℝ b rest endPt → OrderedPart ℝ a (b :: rest) endPt

/--
  Suficiencia (⇐) del Teorema de Descomposición de Jordan:
  Si `f = f₁ - f₂` con `f₁, f₂` monótonas crecientes, la suma de variación sobre
  cualquier partición `a ≤ ... ≤ b` está acotada por `(f₁(b) - f₁(a)) + (f₂(b) - f₂(a))`.
-/
theorem jordan_sufficiency {R : Type} (ℝ : JordanReal R)
    (f f₁ f₂ : R → R)
    (h_decomp : ∀ x, f x = ℝ.sub (f₁ x) (f₂ x))
    (h₁ : MonotoneR ℝ f₁) (h₂ : MonotoneR ℝ f₂)
    {a b : R} {pts : List R} (hP : OrderedPart ℝ a pts b) :
    ℝ.le (varSum ℝ f a pts) (ℝ.add (ℝ.sub (f₁ b) (f₁ a)) (ℝ.sub (f₂ b) (f₂ a))) := by
  induction hP with
  | nil x =>
    simp only [varSum, ℝ.sub_self, ℝ.add_zero]
    exact ℝ.le_refl ℝ.zero
  | @cons x y endPt rest hxy hrest ih =>
    simp only [varSum]
    -- Paso individual: |f(y) - f(x)| ≤ (f₁(y) - f₁(x)) + (f₂(y) - f₂(x))
    have hstep : ℝ.le (ℝ.abs (ℝ.sub (f y) (f x)))
        (ℝ.add (ℝ.sub (f₁ y) (f₁ x)) (ℝ.sub (f₂ y) (f₂ x))) := by
      rw [h_decomp y, h_decomp x, ℝ.sub_sub_eq]
      have ht := ℝ.abs_sub_triangle (ℝ.sub (f₁ y) (f₁ x)) (ℝ.sub (f₂ y) (f₂ x))
      rw [ℝ.abs_of_nonneg (ℝ.nonneg_sub_of_le (h₁ hxy)),
          ℝ.abs_of_nonneg (ℝ.nonneg_sub_of_le (h₂ hxy))] at ht
      exact ht
    have hsum := ℝ.add_le_add hstep ih
    rw [ℝ.add_add_swap, ℝ.telescope (f₁ x) (f₁ y) (f₁ endPt),
        ℝ.telescope (f₂ x) (f₂ y) (f₂ endPt)] at hsum
    exact hsum

/--
  Necesidad (⇒) del Teorema de Descomposición de Jordan:
  Si `V` es una función de variación total que cumple `|f(y) - f(x)| ≤ V(y) - V(x)`
  para `x ≤ y`, entonces `V` y `g(x) := V(x) - f(x)` son monótonas crecientes
  y `f(x) = V(x) - g(x)`.
-/
theorem jordan_necessity {R : Type} (ℝ : JordanReal R)
    (f V : R → R)
    (hV_mono : MonotoneR ℝ V)
    (hV_dom : ∀ {x y : R}, ℝ.le x y → ℝ.le (ℝ.abs (ℝ.sub (f y) (f x))) (ℝ.sub (V y) (V x))) :
    let g := fun x => ℝ.sub (V x) (f x)
    MonotoneR ℝ V ∧ MonotoneR ℝ g ∧ (∀ x, f x = ℝ.sub (V x) (g x)) := by
  refine ⟨hV_mono, ?_, ?_⟩
  · intro x y hxy
    have h1 : ℝ.le (ℝ.sub (f y) (f x)) (ℝ.sub (V y) (V x)) :=
      ℝ.le_trans (ℝ.le_abs_self _) (hV_dom hxy)
    exact ℝ.le_add_of_sub_le h1
  · intro x
    exact (ℝ.sub_sub_cancel (V x) (f x)).symm
