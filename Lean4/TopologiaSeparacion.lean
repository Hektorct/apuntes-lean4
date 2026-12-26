/-
  Topología: Ejemplos de axiomas de separación T₀ y T₁.
  Traducción exacta de la sección de ejemplos en `TOPOLOGIA PROYECTO` (`main.tex`):
    1. Espacio de Sierpiński X = {a, b}, τ = {∅, {a}, X} es T₀ y NO es T₁.
    2. Topología cofinita en ℕ es T₁ y NO es T₂ (Hausdorff).
-/

/-- Estructura mínima de un espacio topológico sobre `X`. -/
structure TopSpace (X : Type) where
  IsOpen : (X → Prop) → Prop
  isOpen_empty : IsOpen (fun _ => False)
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)

/-- Propiedad T₀ (Kolmogorov): dados x ≠ y, algún abierto contiene a uno y no al otro. -/
def IsT0 {X : Type} (T : TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ U, T.IsOpen U ∧ ((U x ∧ ¬ U y) ∨ (U y ∧ ¬ U x))

/-- Propiedad T₁ (Fréchet): dados x ≠ y, existe un abierto que contiene a y pero no a x. -/
def IsT1 {X : Type} (T : TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ U, T.IsOpen U ∧ U y ∧ ¬ U x

/-- Propiedad T₂ (Hausdorff): dados x ≠ y, existen abiertos disjuntos que los separan. -/
def IsT2 {X : Type} (T : TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ U V, T.IsOpen U ∧ T.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

/-! ### Ejemplo 1: Espacio de Sierpiński `X = {a, b}`, `τ = {∅, {a}, X}` -/

inductive Sierp where
  | a
  | b
  deriving DecidableEq

def sierpOpen (U : Sierp → Prop) : Prop :=
  (∀ x, ¬ U x) ∨ (U Sierp.a ∧ ¬ U Sierp.b) ∨ (∀ x, U x)

def sierpSpace : TopSpace Sierp where
  IsOpen := sierpOpen
  isOpen_empty := Or.inl (fun _ h => h)
  isOpen_univ := Or.inr (Or.inr (fun _ => trivial))
  isOpen_inter := by
    intro U V hU hV
    rcases hU with hU | ⟨hUa, hUb⟩ | hU
    · exact Or.inl (fun x ⟨hx, _⟩ => hU x hx)
    · rcases hV with hV | ⟨hVa, hVb⟩ | hV
      · exact Or.inl (fun x ⟨_, hx⟩ => hV x hx)
      · exact Or.inr (Or.inl ⟨⟨hUa, hVa⟩, fun ⟨hb, _⟩ => hUb hb⟩)
      · exact Or.inr (Or.inl ⟨⟨hUa, hV Sierp.a⟩, fun ⟨hb, _⟩ => hUb hb⟩)
    · rcases hV with hV | ⟨hVa, hVb⟩ | hV
      · exact Or.inl (fun x ⟨_, hx⟩ => hV x hx)
      · exact Or.inr (Or.inl ⟨⟨hU Sierp.a, hVa⟩, fun ⟨_, hb⟩ => hVb hb⟩)
      · exact Or.inr (Or.inr (fun x => ⟨hU x, hV x⟩))

/-- El espacio de Sierpiński es T₀. -/
theorem sierp_isT0 : IsT0 sierpSpace := by
  intro x y hxy
  let U : Sierp → Prop := fun z => z = Sierp.a
  have hU : sierpSpace.IsOpen U := Or.inr (Or.inl ⟨rfl, fun h => Sierp.noConfusion h⟩)
  cases x with
  | a =>
    cases y with
    | a => exact absurd rfl hxy
    | b => exact ⟨U, hU, Or.inl ⟨rfl, fun h => Sierp.noConfusion h⟩⟩
  | b =>
    cases y with
    | a => exact ⟨U, hU, Or.inr ⟨rfl, fun h => Sierp.noConfusion h⟩⟩
    | b => exact absurd rfl hxy

/-- El espacio de Sierpiński NO es T₁ (no hay abierto que contenga a `b` y no a `a`). -/
theorem sierp_not_isT1 : ¬ IsT1 sierpSpace := by
  intro hT1
  obtain ⟨U, hU, hUb, hUa⟩ := hT1 Sierp.a Sierp.b (fun h => Sierp.noConfusion h)
  rcases hU with h | ⟨_, hnb⟩ | h
  · exact h Sierp.b hUb
  · exact hnb hUb
  · exact hUa (h Sierp.a)

/-! ### Ejemplo 2: Topología cofinita en `ℕ` (es T₁ y no es T₂) -/

/-- Un subconjunto de `ℕ` es cofinito si su complemento está contenido en un intervalo `[0, M]`. -/
def CofiniteNat (U : Nat → Prop) : Prop :=
  ∃ M : Nat, ∀ n : Nat, n > M → U n

def cofiniteOpen (U : Nat → Prop) : Prop :=
  (∀ n, ¬ U n) ∨ CofiniteNat U

def cofiniteNatSpace : TopSpace Nat where
  IsOpen := cofiniteOpen
  isOpen_empty := Or.inl (fun _ h => h)
  isOpen_univ := Or.inr ⟨0, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV
    rcases hU with hU | ⟨MU, hMU⟩
    · exact Or.inl (fun n ⟨hn, _⟩ => hU n hn)
    · rcases hV with hV | ⟨MV, hMV⟩
      · exact Or.inl (fun n ⟨_, hn⟩ => hV n hn)
      · refine Or.inr ⟨max MU MV, fun n hn => ?_⟩
        exact ⟨hMU n (Nat.lt_of_le_of_lt (Nat.le_max_left MU MV) hn),
               hMV n (Nat.lt_of_le_of_lt (Nat.le_max_right MU MV) hn)⟩

/-- `ℕ` con la topología cofinita es T₁: dado `x ≠ y`, `ℕ \ {x}` es abierto y contiene a `y`. -/
theorem cofiniteNat_isT1 : IsT1 cofiniteNatSpace := by
  intro x y hxy
  refine ⟨fun n => n ≠ x, Or.inr ⟨x, fun n hn hnx => ?_⟩, hxy.symm, fun h => h rfl⟩
  omega

/-- `ℕ` con la topología cofinita NO es T₂ (Hausdorff): dos abiertos no vacíos siempre se intersectan. -/
theorem cofiniteNat_not_isT2 : ¬ IsT2 cofiniteNatSpace := by
  intro hT2
  obtain ⟨U, V, hU, hV, hU0, hV1, hdisj⟩ := hT2 0 1 (by decide)
  rcases hU with h | ⟨MU, hMU⟩
  · exact h 0 hU0
  · rcases hV with h | ⟨MV, hMV⟩
    · exact h 1 hV1
    · let z := max MU MV + 1
      have hzU : U z := hMU z (by omega)
      have hzV : V z := hMV z (by omega)
      exact hdisj z ⟨hzU, hzV⟩
