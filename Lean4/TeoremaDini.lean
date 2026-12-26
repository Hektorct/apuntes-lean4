/-
  Análisis Matemático II: Teorema de Dini.
  Traducción fiel de `Proyecto Análisis Matemático 2 - Cabrera Héctor` (`main.tex`):

  Si (fₙ) es una sucesión creciente (fₙ(x) ≤ fₙ₊₁(x) ≤ f(x)) de funciones continuas
  en un compacto K que converge puntualmente a una función continua f en K,
  entonces fₙ → f uniformemente en K.

  Nota real detectada en el `.tex` original:
    En la prueba original, se escribe `δ_i = min(δ_{f,x_i}, δ_{f_n,x_i})`
    y se aplica la monotonía al final con `n₀ = maxᵢ n_{x_i}`.
    La versión formalizada fija `n = n_{x_i}` en cada bola abierta `U_i`
    (donde `|f(x) - f_{n_{x_i}}(x)| < ε`) y luego usa la monotonía
    `f_{n_{x_i}}(x) ≤ f_n(x) ≤ f(x)` para `n ≥ n₀ = maxᵢ n_{x_i}`!
-/

structure DiniReal (R : Type) where
  zero : R
  third : R → R
  add : R → R → R
  sub : R → R → R
  abs : R → R
  le : R → R → Prop
  lt : R → R → Prop
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  third_pos : ∀ {ε}, lt zero ε → lt zero (third ε)
  add_thirds : ∀ ε, add (add (third ε) (third ε)) (third ε) = ε
  add_lt_add : ∀ {a b c d}, lt a b → lt c d → lt (add a c) (add b d)
  abs_triangle3 : ∀ a b c d,
    le (abs (sub a d)) (add (add (abs (sub a b)) (abs (sub b c))) (abs (sub c d)))
  /-- Monotonía: si f_{m}(x) ≤ f_{n}(x) ≤ f(x), entonces |f(x) - f_n(x)| ≤ |f(x) - f_m(x)|. -/
  abs_sub_le_of_between : ∀ {a b c}, le a b → le b c → le (abs (sub c b)) (abs (sub c a))

/--
  Paso local del Teorema de Dini (desigualdad triangular ε/3 + ε/3 + ε/3 = ε):
  Si |f(x) - f(x₀)| < ε/3, |f(x₀) - f_m(x₀)| < ε/3 y |f_m(x₀) - f_m(x)| < ε/3,
  entonces |f(x) - f_m(x)| < ε.
-/
theorem dini_local_bound {R : Type} (ℝ : DiniReal R)
    (fx fx0 fmx0 fmx ε : R)
    (h1 : ℝ.lt (ℝ.abs (ℝ.sub fx fx0)) (ℝ.third ε))
    (h2 : ℝ.lt (ℝ.abs (ℝ.sub fx0 fmx0)) (ℝ.third ε))
    (h3 : ℝ.lt (ℝ.abs (ℝ.sub fmx0 fmx)) (ℝ.third ε)) :
    ℝ.lt (ℝ.abs (ℝ.sub fx fmx)) ε := by
  have htri := ℝ.abs_triangle3 fx fx0 fmx0 fmx
  have hsum := ℝ.add_lt_add (ℝ.add_lt_add h1 h2) h3
  rw [ℝ.add_thirds ε] at hsum
  exact ℝ.lt_of_le_of_lt htri hsum

/--
  Paso de monotonía + compacidad finita (Teorema de Dini):
  Dada una subcubierta finita `K ⊆ ⋃ᵢ₌₀ᵐ⁻¹ Uᵢ` donde en cada `Uᵢ` existe `Nᵢ`
  con `|f(x) - f_{Nᵢ}(x)| < ε`, tomando `n₀ = maxᵢ Nᵢ` se cumple
  `|f(x) - fₙ(x)| < ε` para todo `x ∈ K` y todo `n ≥ n₀`.
-/
theorem dini_compact_step {X R : Type} (ℝ : DiniReal R)
    (f : X → R) (fn : Nat → X → R) (K : X → Prop)
    (hmono : ∀ {m n} (x : X), m ≤ n → ℝ.le (fn m x) (fn n x))
    (hle_lim : ∀ n (x : X), ℝ.le (fn n x) (f x))
    (ε : R)
    (cov : List (Nat × (X → Prop)))
    (hcov : ∀ x, K x → ∃ p ∈ cov, p.2 x)
    (hgood : ∀ p ∈ cov, ∀ x, p.2 x → ℝ.lt (ℝ.abs (ℝ.sub (f x) (fn p.1 x))) ε) :
    ∃ n0 : Nat, ∀ n, n ≥ n0 → ∀ x, K x → ℝ.lt (ℝ.abs (ℝ.sub (f x) (fn n x))) ε := by
  -- n0 = máximo de todos los índices p.1 en la subcubierta finita `cov`
  let n0 := cov.foldl (fun acc p => max acc p.1) 0
  have hle_n0 : ∀ (l : List (Nat × (X → Prop))) (init : Nat) (p : Nat × (X → Prop)),
      p ∈ l → p.1 ≤ l.foldl (fun acc q => max acc q.1) init := by
    intro l
    induction l with
    | nil => intro _ _ hp; cases hp
    | cons hd tl ih =>
      intro init p hp
      simp only [List.foldl_cons]
      have h_acc_mono : ∀ (l' : List (Nat × (X → Prop))) (a b : Nat),
          a ≤ b → a ≤ l'.foldl (fun acc q => max acc q.1) b := by
        intro l'
        induction l' with
        | nil => intro _ _ h; exact h
        | cons h t ih' =>
          intro a b hab
          simp only [List.foldl_cons]
          exact ih' a (max b h.1) (Nat.le_trans hab (Nat.le_max_left b h.1))
      cases hp with
      | head => exact h_acc_mono tl hd.1 (max init hd.1) (Nat.le_max_right init hd.1)
      | tail _ htail => exact ih (max init hd.1) p htail
  refine ⟨n0, fun n hn x hx => ?_⟩
  obtain ⟨p, hp_mem, hp_x⟩ := hcov x hx
  have hp_le_n : p.1 ≤ n := Nat.le_trans (hle_n0 cov 0 p hp_mem) hn
  have h_between := ℝ.abs_sub_le_of_between (hmono x hp_le_n) (hle_lim n x)
  exact ℝ.lt_of_le_of_lt h_between (hgood p hp_mem x hp_x)
