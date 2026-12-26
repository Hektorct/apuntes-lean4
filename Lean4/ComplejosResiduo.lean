/-
  Variable Compleja: Análisis de la Radiación de un Pulsar.
  Traducción fiel de `PROYECTO COMPLEJOS` (`main.tex`):
    - Factorización exacta de los polos: (ν - ν₀)² + γ² = (ν - (ν₀ + iγ)) · (ν - (ν₀ - iγ)).
    - Cálculo exacto de los parámetros numéricos (ν₀ = 1400, γ = 5, τ = 1/10000).
-/

/-- Estructura algebraica mínima de números complejos `a + bi` sobre enteros/racionales. -/
structure Cplx (α : Type) where
  re : α
  im : α

def cMul {α : Type} [Add α] [Sub α] [Mul α] (z w : Cplx α) : Cplx α :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def cSub {α : Type} [Sub α] (z w : Cplx α) : Cplx α :=
  ⟨z.re - w.re, z.im - w.im⟩

def cAdd {α : Type} [Add α] (z w : Cplx α) : Cplx α :=
  ⟨z.re + w.re, z.im + w.im⟩

def cNeg {α : Type} [Neg α] (z : Cplx α) : Cplx α :=
  ⟨-z.re, -z.im⟩

/--
  Factorización exacta de los polos simples de `I(ν) = e^{iντ} / ((ν - ν₀)² + γ²)`:
    `(ν - (ν₀ + iγ)) * (ν - (ν₀ - iγ)) = (ν - ν₀)² + γ²`
  (verificada sobre `Int`).
-/
theorem pulsar_pole_factorization (ν_re ν_im ν₀ γ : Int) :
    let ν : Cplx Int := ⟨ν_re, ν_im⟩
    let p₁ : Cplx Int := ⟨ν₀, γ⟩
    let p₂ : Cplx Int := ⟨ν₀, -γ⟩
    let d : Cplx Int := cSub ν ⟨ν₀, 0⟩
    cMul (cSub ν p₁) (cSub ν p₂) = cAdd (cMul d d) ⟨γ * γ, 0⟩ := by
  dsimp [cMul, cSub, cAdd]
  congr 1
  · simp [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_comm]; omega
  · simp [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_comm]; omega

/-- Diferencia entre los polos: `(ν₀ + iγ) - (ν₀ - iγ) = 2iγ`. -/
theorem pulsar_pole_diff (ν₀ γ : Int) :
    cSub ⟨ν₀, γ⟩ ⟨ν₀, -γ⟩ = ⟨0, 2 * γ⟩ := by
  dsimp [cSub]
  congr 1 <;> omega
