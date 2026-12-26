/-
  Teoría de Probabilidad:
  Convergencia en distribución a una constante c implica convergencia en probabilidad a c.

  Demostración formal en Lean 4 (sin dependencias externas / sin Mathlib):
  Dado un modelo mínimo de cuerpo ordenado `R` (como ℝ) y un espacio de
  probabilidad `(Ω, P)` que cumple:
    1. No negatividad:        0 ≤ P A
    2. Monotonía:             (∀ ω, A ω → B ω) → P A ≤ P B
    3. Complemento:           P (fun ω => ¬ A ω) = 1 - P A
    4. Subaditividad finita:  P (fun ω => A ω ∨ B ω) ≤ P A + P B

  Teorema (`conv_dist_const_imp_conv_prob`):
    Si para todo t < c,  P {ω | X n ω ≤ t} → 0,
    y  para todo t > c,  P {ω | X n ω ≤ t} → 1,
    entonces para todo ε > 0:
      P {ω | |X n ω - c| ≥ ε} → 0.
-/

structure OrderedFieldData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  half : R → R
  le : R → R → Prop
  lt : R → R → Prop
  abs : R → R
  -- Propiedades básicas de orden y aritmética
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  lt_of_le_of_lt : ∀ {x y z}, le x y → lt y z → lt x z
  lt_of_lt_of_le : ∀ {x y z}, lt x y → le y z → lt x z
  lt_irrefl : ∀ x, ¬ lt x x
  half_pos : ∀ {x}, lt zero x → lt zero (half x)
  half_lt : ∀ {x}, lt zero x → lt (half x) x
  add_halves : ∀ x, add (half x) (half x) = x
  add_lt_add : ∀ {a b c d}, lt a b → lt c d → lt (add a c) (add b d)
  sub_self_zero : ∀ x, sub x x = zero
  sub_zero : ∀ x, sub x zero = x
  sub_pos_lt : ∀ {c δ}, lt zero δ → lt (sub c δ) c
  add_pos_gt : ∀ {c δ}, lt zero δ → lt c (add c δ)
  le_sub_of_abs_ge : ∀ {x c ε δ},
    lt zero ε → lt δ ε → le ε (abs (sub x c)) →
    le x (sub c δ) ∨ lt (add c δ) x
  lt_of_abs_sub_one_lt : ∀ {p η},
    le p one → lt (abs (sub p one)) η → lt (sub one p) η
  lt_of_abs_sub_zero_lt : ∀ {p η},
    le zero p → lt (abs (sub p zero)) η → lt p η
  abs_sub_zero_eq : ∀ {p}, le zero p → abs (sub p zero) = p

/-- Convergencia ε–N de una sucesión `a : Nat → R` hacia `L : R`. -/
def Tendsto {R : Type} (F : OrderedFieldData R) (a : Nat → R) (L : R) : Prop :=
  ∀ η, F.lt F.zero η → ∃ N : Nat, ∀ n, n ≥ N → F.lt (F.abs (F.sub (a n) L)) η

/-- Axiomas mínimos de una probabilidad `P` sobre eventos `Ω → Prop`. -/
structure ProbSpace (Ω R : Type) (F : OrderedFieldData R) where
  P : (Ω → Prop) → R
  nonneg : ∀ A, F.le F.zero (P A)
  le_one : ∀ A, F.le (P A) F.one
  mono : ∀ {A B}, (∀ ω, A ω → B ω) → F.le (P A) (P B)
  compl : ∀ A, P (fun ω => ¬ A ω) = F.sub F.one (P A)
  subadd : ∀ A B, F.le (P (fun ω => A ω ∨ B ω)) (F.add (P A) (P B))

/-- Convergencia en distribución hacia una constante `c`. -/
def ConvInDistConst {Ω R : Type} (F : OrderedFieldData R) (μ : ProbSpace Ω R F)
    (X : Nat → Ω → R) (c : R) : Prop :=
  (∀ t, F.lt t c → Tendsto F (fun n => μ.P (fun ω => F.le (X n ω) t)) F.zero) ∧
  (∀ t, F.lt c t → Tendsto F (fun n => μ.P (fun ω => F.le (X n ω) t)) F.one)

/-- Convergencia en probabilidad hacia una constante `c`. -/
def ConvInProbConst {Ω R : Type} (F : OrderedFieldData R) (μ : ProbSpace Ω R F)
    (X : Nat → Ω → R) (c : R) : Prop :=
  ∀ ε, F.lt F.zero ε →
    Tendsto F (fun n => μ.P (fun ω => F.le ε (F.abs (F.sub (X n ω) c)))) F.zero

/-- Teorema principal: `X_n →ᵈ c` implica `X_n →ᴾ c`. -/
theorem conv_dist_const_imp_conv_prob
    {Ω R : Type} (F : OrderedFieldData R) (μ : ProbSpace Ω R F)
    (X : Nat → Ω → R) (c : R)
    (h : ConvInDistConst F μ X c) :
    ConvInProbConst F μ X c := by
  intro ε hε η hη
  -- Elegimos δ = ε / 2 > 0 de modo que c - δ < c < c + δ
  let δ := F.half ε
  have hδ_pos : F.lt F.zero δ := F.half_pos hε
  have hδ_lt_ε : F.lt δ ε := F.half_lt hε
  have ht_left : F.lt (F.sub c δ) c := F.sub_pos_lt hδ_pos
  have ht_right : F.lt c (F.add c δ) := F.add_pos_gt hδ_pos
  -- Usamos η / 2 para acotar cada cola
  have hη2_pos : F.lt F.zero (F.half η) := F.half_pos hη
  obtain ⟨N₁, hN₁⟩ := h.1 (F.sub c δ) ht_left (F.half η) hη2_pos
  obtain ⟨N₂, hN₂⟩ := h.2 (F.add c δ) ht_right (F.half η) hη2_pos
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn₁ : n ≥ N₁ := Nat.le_trans (Nat.le_max_left N₁ N₂) hn
  have hn₂ : n ≥ N₂ := Nat.le_trans (Nat.le_max_right N₁ N₂) hn
  -- Eventos
  let E_abs : Ω → Prop := fun ω => F.le ε (F.abs (F.sub (X n ω) c))
  let E_left : Ω → Prop := fun ω => F.le (X n ω) (F.sub c δ)
  let E_right_le : Ω → Prop := fun ω => F.le (X n ω) (F.add c δ)
  -- Inclusión: {|X_n - c| ≥ ε} ⊆ {X_n ≤ c - δ} ∪ ¬{X_n ≤ c + δ}
  have h_sub : ∀ ω, E_abs ω → E_left ω ∨ ¬ E_right_le ω := by
    intro ω hω
    cases F.le_sub_of_abs_ge hε hδ_lt_ε hω with
    | inl hl => exact Or.inl hl
    | inr hr =>
      exact Or.inr (fun hle => by
        -- Contradicción: X_n ω ≤ c + δ y c + δ < X_n ω
        have : F.lt (F.add c δ) (F.add c δ) := F.lt_of_lt_of_le hr hle
        exact F.lt_irrefl _ this)
  -- Monotonía + subaditividad + complemento
  have h_bound : F.le (μ.P E_abs) (F.add (μ.P E_left) (F.sub F.one (μ.P E_right_le))) := by
    have h1 := μ.mono h_sub
    have h2 := μ.subadd E_left (fun ω => ¬ E_right_le ω)
    rw [μ.compl E_right_le] at h2
    exact F.le_trans h1 h2
  have h_left_lt : F.lt (μ.P E_left) (F.half η) :=
    F.lt_of_abs_sub_zero_lt (μ.nonneg E_left) (hN₁ n hn₁)
  have h_right_lt : F.lt (F.sub F.one (μ.P E_right_le)) (F.half η) :=
    F.lt_of_abs_sub_one_lt (μ.le_one E_right_le) (hN₂ n hn₂)
  have h_sum_lt : F.lt (F.add (μ.P E_left) (F.sub F.one (μ.P E_right_le))) η := by
    have := F.add_lt_add h_left_lt h_right_lt
    rwa [F.add_halves η] at this
  have h_prob_lt : F.lt (μ.P E_abs) η := F.lt_of_le_of_lt h_bound h_sum_lt
  rw [F.abs_sub_zero_eq (μ.nonneg E_abs)]
  exact h_prob_lt
