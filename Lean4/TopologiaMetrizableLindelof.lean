/-
  Topología: Estudio de Espacios Metrizables y Espacios de Lindelöf.
  Traducción fiel de `PROYECTO DE TOPOLOGÍA` (`elsarticle-template-harv.tex`):
    - Lema 13.2 (criterio de base para una topología).
    - Parte (a): Todo espacio metrizable con un subconjunto denso numerable
      tiene una base numerable.
    - Parte (b): Todo espacio metrizable de Lindelöf tiene una base numerable.
-/

/-- Estructura mínima de un espacio métrico `(X, d)` con distancias en `R`. -/
structure MetricData (X R : Type) where
  zero : R
  le : R → R → Prop
  lt : R → R → Prop
  add : R → R → R
  half : R → R
  invNat : Nat → R
  min : R → R → R
  d : X → X → R
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, le (d x z) (add (d x y) (d y z))
  le_of_lt : ∀ {a b}, lt a b → le a b
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ {a b c}, lt a b → le b c → lt a c
  add_lt_add : ∀ {a b c d}, lt a b → lt c d → lt (add a c) (add b d)
  half_pos : ∀ {ε}, lt zero ε → lt zero (half ε)
  add_halves : ∀ ε, add (half ε) (half ε) = ε
  invNat_pos : ∀ n : Nat, lt zero (invNat n)
  min_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (min a b)
  min_le_left : ∀ a b, le (min a b) a
  min_le_right : ∀ a b, le (min a b) b
  /-- Propiedad arquimediana: para todo r > 0 existe n tal que 1/(n+1) < r. -/
  exists_invNat_lt : ∀ {r}, lt zero r → ∃ n : Nat, lt (invNat n) r

/-- Bola abierta `B(x, r) = { y | d(x, y) < r }`. -/
def OpenBall {X R : Type} (M : MetricData X R) (x : X) (r : R) : X → Prop :=
  fun y => M.lt (M.d x y) r

/-- `U` es abierto en la topología inducida por la métrica `M`. -/
def MetricOpen {X R : Type} (M : MetricData X R) (U : X → Prop) : Prop :=
  ∀ x, U x → ∃ ε, M.lt M.zero ε ∧ ∀ y, OpenBall M x ε y → U y

/-- Criterio del Lema 13.2 (Munkres): `C` genera la topología métrica. -/
def IsBasisCriterion {X R : Type} (M : MetricData X R) (C : (X → Prop) → Prop) : Prop :=
  ∀ U, MetricOpen M U → ∀ x, U x →
    ∃ B, C B ∧ B x ∧ ∀ y, B y → U y

/-- Subconjunto denso `A` en `(X, M)`. -/
def IsDense {X R : Type} (M : MetricData X R) (A : X → Prop) : Prop :=
  ∀ x r, M.lt M.zero r → ∃ a, A a ∧ OpenBall M x r a

/-- Espacio de Lindelöf (para cubiertas de bolas abiertas indexadas por `X`). -/
def IsLindelofBalls {X R : Type} (M : MetricData X R) : Prop :=
  ∀ r, M.lt M.zero r →
    ∃ cover : Nat → X, ∀ x : X, ∃ k : Nat, OpenBall M (cover k) r x

/--
  Lema 13.2:
  Si `C` cumple el criterio de base (para todo abierto `U` y `x ∈ U`, existe `B ∈ C`
  con `x ∈ B ⊆ U`), entonces `C` cubre `X` y la intersección de dos elementos de `C`
  contiene un elemento de `C` alrededor de cada uno de sus puntos.
-/
theorem lemma_13_2 {X R : Type} (M : MetricData X R)
    (C : (X → Prop) → Prop)
    (hC_open : ∀ B, C B → MetricOpen M B)
    (hC : IsBasisCriterion M C) :
    (∀ x : X, ∃ B, C B ∧ B x) ∧
    (∀ B₁ B₂ x, C B₁ → C B₂ → B₁ x → B₂ x →
      ∃ B₃, C B₃ ∧ B₃ x ∧ ∀ y, B₃ y → B₁ y ∧ B₂ y) := by
  constructor
  · intro x
    have h_univ : MetricOpen M (fun _ => True) := by
      intro _ _
      exact ⟨M.invNat 0, M.invNat_pos 0, fun _ _ => trivial⟩
    obtain ⟨B, hB, hx, _⟩ := hC (fun _ => True) h_univ x trivial
    exact ⟨B, hB, hx⟩
  · intro B₁ B₂ x hB₁ hB₂ hx₁ hx₂
    have h_inter : MetricOpen M (fun y => B₁ y ∧ B₂ y) := by
      intro z ⟨hz₁, hz₂⟩
      obtain ⟨ε₁, hε₁, hs₁⟩ := hC_open B₁ hB₁ z hz₁
      obtain ⟨ε₂, hε₂, hs₂⟩ := hC_open B₂ hB₂ z hz₂
      refine ⟨M.min ε₁ ε₂, M.min_pos hε₁ hε₂, fun y hy => ?_⟩
      exact ⟨hs₁ y (M.lt_of_lt_of_le hy (M.min_le_left ε₁ ε₂)),
             hs₂ y (M.lt_of_lt_of_le hy (M.min_le_right ε₁ ε₂))⟩
    exact hC (fun y => B₁ y ∧ B₂ y) h_inter x ⟨hx₁, hx₂⟩

/--
  Parte (a): Todo espacio metrizable con un subconjunto denso numerable `A`
  tiene una base numerable `B = { B(a, 1/(n+1)) | a ∈ A, n ∈ ℕ }`.
-/
theorem separable_metric_second_countable {X R : Type} (M : MetricData X R)
    (A : Nat → X) (hA_dense : ∀ x r, M.lt M.zero r → ∃ i : Nat, OpenBall M x r (A i)) :
    IsBasisCriterion M (fun B => ∃ i n : Nat, B = OpenBall M (A i) (M.invNat n)) := by
  intro U hU x hx
  obtain ⟨ε, hε, hball⟩ := hU x hx
  have hε2 : M.lt M.zero (M.half ε) := M.half_pos hε
  obtain ⟨n, hn⟩ := M.exists_invNat_lt hε2
  -- `1/(n+1) < ε/2`, por densidad existe `A i ∈ B(x, 1/(n+1))`
  obtain ⟨i, hi⟩ := hA_dense x (M.invNat n) (M.invNat_pos n)
  refine ⟨OpenBall M (A i) (M.invNat n), ⟨i, n, rfl⟩, ?_, ?_⟩
  · -- x ∈ B(A i, 1/(n+1)) por simetría
    show M.lt (M.d (A i) x) (M.invNat n)
    rw [M.symm]
    exact hi
  · -- B(A i, 1/(n+1)) ⊆ B(x, ε) ⊆ U por desigualdad triangular
    intro y hy
    apply hball y
    have htri := M.triangle x (A i) y
    have hsum : M.lt (M.add (M.d x (A i)) (M.d (A i) y)) ε := by
      have h1 : M.lt (M.d x (A i)) (M.half ε) := M.lt_of_lt_of_le hi (M.le_of_lt hn)
      have h2 : M.lt (M.d (A i) y) (M.half ε) := M.lt_of_lt_of_le hy (M.le_of_lt hn)
      have := M.add_lt_add h1 h2
      rwa [M.add_halves ε] at this
    exact M.lt_of_le_of_lt htri hsum

/--
  Parte (b): Todo espacio metrizable de Lindelöf tiene una base numerable
  `B = ⋃_{n ∈ ℕ} B_n`, donde `B_n` es una subcubierta numerable de `{ B(x, 1/(n+1)) | x ∈ X }`.
-/
theorem lindelof_metric_second_countable {X R : Type} (M : MetricData X R)
    (hL : IsLindelofBalls M) :
    ∃ B : Nat → Nat → (X → Prop),
      IsBasisCriterion M (fun S => ∃ n k : Nat, S = B n k) := by
  let cover (n : Nat) : Nat → X := Classical.choose (hL (M.invNat n) (M.invNat_pos n))
  have hcover (n : Nat) (x : X) : ∃ k : Nat, OpenBall M (cover n k) (M.invNat n) x :=
    Classical.choose_spec (hL (M.invNat n) (M.invNat_pos n)) x
  refine ⟨fun n k => OpenBall M (cover n k) (M.invNat n), ?_⟩
  intro U hU x hx
  obtain ⟨ε, hε, hball⟩ := hU x hx
  have hε2 : M.lt M.zero (M.half ε) := M.half_pos hε
  obtain ⟨n, hn⟩ := M.exists_invNat_lt hε2
  obtain ⟨k, hk⟩ := hcover n x
  refine ⟨OpenBall M (cover n k) (M.invNat n), ⟨n, k, rfl⟩, hk, ?_⟩
  intro y hy
  apply hball y
  have htri := M.triangle x (cover n k) y
  have hxk : M.lt (M.d x (cover n k)) (M.invNat n) := by
    rw [M.symm]
    exact hk
  have h1 : M.lt (M.d x (cover n k)) (M.half ε) := M.lt_of_lt_of_le hxk (M.le_of_lt hn)
  have h2 : M.lt (M.d (cover n k) y) (M.half ε) := M.lt_of_lt_of_le hy (M.le_of_lt hn)
  have hsum : M.lt (M.add (M.d x (cover n k)) (M.d (cover n k) y)) ε := by
    have := M.add_lt_add h1 h2
    rwa [M.add_halves ε] at this
  exact M.lt_of_le_of_lt htri hsum
