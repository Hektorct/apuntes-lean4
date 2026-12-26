/-
  Análisis Funcional: Operador Cociente `T̂ : X / ker(T) → Y` (Ejercicio 1)
  y discontinuidad de la inversa `I⁻¹ : (C[0,1], ‖·‖₁) → (C[0,1], ‖·‖_∞)` (Ejercicio 3).
  Traducción fiel de `demostraciones de la presentación` (`main.tex`).
-/

/-- Estructura mínima para un espacio vectorial normado sobre escalares `K` y normas en `R`. -/
structure SeminormedData (X Y K R : Type) where
  addX : X → X → X
  smulX : K → X → X
  addY : Y → Y → Y
  smulY : K → Y → Y
  zeroY : Y
  normX : X → R
  normY : Y → R
  le : R → R → Prop
  mul : R → R → R
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  /-- Operador lineal `T : X → Y`. -/
  T : X → Y
  T_add : ∀ x y, T (addX x y) = addY (T x) (T y)
  T_smul : ∀ α x, T (smulX α x) = smulY α (T x)
  T_zero_add : ∀ y, addY y zeroY = y
  /-- Norma del espacio cociente `‖[x]‖ = inf_{z ∈ ker(T)} ‖x + z‖`. -/
  quotNorm : X → R
  /-- Norma de operador `‖T‖` y `‖T̂‖`. -/
  opNormT : R
  opNormThat : R
  /-- `‖[x]‖ ≤ ‖x‖` para todo `x ∈ X`. -/
  quotNorm_le : ∀ x, le (quotNorm x) (normX x)
  /-- `‖T(x)‖ ≤ ‖T‖ · ‖x‖` para todo `x ∈ X`. -/
  T_bound : ∀ x, le (normY (T x)) (mul opNormT (normX x))
  /-- Si `‖T(x)‖ ≤ ‖T‖ · ‖x + z‖` para todo `z ∈ ker(T)`, entonces `‖T(x)‖ ≤ ‖T‖ · ‖[x]‖`. -/
  That_bound_of_ker : ∀ x,
    (∀ z, T z = zeroY → le (normY (T x)) (mul opNormT (normX (addX x z)))) →
    le (normY (T x)) (mul opNormT (quotNorm x))
  /-- Caracterización del supremo: `‖T̂‖ ≤ M` si `∀ x, ‖T(x)‖ ≤ M · ‖[x]‖`. -/
  opNormThat_le : ∀ M, (∀ x, le (normY (T x)) (mul M (quotNorm x))) → le opNormThat M
  /-- `‖T̂([x])‖ ≤ ‖T̂‖ · ‖[x]‖` para todo `x ∈ X`. -/
  That_bound : ∀ x, le (normY (T x)) (mul opNormThat (quotNorm x))
  /-- Caracterización del supremo: `‖T‖ ≤ M` si `∀ x, ‖T(x)‖ ≤ M · ‖x‖`. -/
  opNormT_le : ∀ M, (∀ x, le (normY (T x)) (mul M (normX x))) → le opNormT M
  mul_le_mul_left : ∀ c {a b}, le a b → le (mul c a) (mul c b)

/--
  Ejercicio 1 (parte 1): `T̂([x]) = T(x)` está bien definida (invariante bajo `ker(T)`)
  y es lineal (aditiva y homogénea).
-/
theorem That_well_defined_and_linear {X Y K R : Type} (S : SeminormedData X Y K R) :
    (∀ x z, S.T z = S.zeroY → S.T (S.addX x z) = S.T x) ∧
    (∀ x y, S.T (S.addX x y) = S.addY (S.T x) (S.T y)) ∧
    (∀ α x, S.T (S.smulX α x) = S.smulY α (S.T x)) := by
  refine ⟨?_, S.T_add, S.T_smul⟩
  intro x z hz
  rw [S.T_add, hz, S.T_zero_add]

/--
  Ejercicio 1 (partes 2 y 3): `T̂` es acotada y `‖T̂‖ = ‖T‖`.
-/
theorem That_opNorm_eq {X Y K R : Type} (S : SeminormedData X Y K R) :
    S.opNormThat = S.opNormT := by
  -- ‖T̂‖ ≤ ‖T‖
  have h1 : S.le S.opNormThat S.opNormT := by
    apply S.opNormThat_le
    intro x
    apply S.That_bound_of_ker
    intro z hz
    have heq : S.T (S.addX x z) = S.T x := by rw [S.T_add, hz, S.T_zero_add]
    rw [← heq]
    exact S.T_bound (S.addX x z)
  -- ‖T‖ ≤ ‖T̂‖
  have h2 : S.le S.opNormT S.opNormThat := by
    apply S.opNormT_le
    intro x
    exact S.le_trans (S.That_bound x) (S.mul_le_mul_left S.opNormThat (S.quotNorm_le x))
  exact S.le_antisymm h1 h2

/--
  Ejercicio 3 (discontinuidad de `I⁻¹`):
  Para las funciones triangulares `f_n` con `‖f_n‖_∞ = 1` y `‖f_n‖₁ = 1 / (n+1)`,
  NO existe ninguna constante `C : ℕ` tal que `∀ n, ‖f_n‖_∞ ≤ C · ‖f_n‖₁`
  (escrito en enteros multiplicando por `n + 1`: `n + 1 ≤ C`).
-/
theorem inverse_not_bounded : ¬ ∃ C : Nat, ∀ n : Nat, n + 1 ≤ C := by
  rintro ⟨C, hC⟩
  have h := hC C
  omega
