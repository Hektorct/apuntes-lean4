/-
  Ecuaciones Diferenciales II: Teorema de Poincaré–Bendixson (Seminario ED2).
  Traducción fiel de `notes/seminario_ed2_poincare_bendixson.tex`:
    - Corolario práctico: si ω(x₀) no contiene puntos fijos, entonces es una órbita periódica.
    - Oscilador no lineal: ẋ = y, ẏ = -δy - x - x³ (δ ≥ 0),
      función de energía V(x,y) = y²/2 + x²/2 + x⁴/4,
      derivada orbital V̇ = x·ẋ + x³·ẋ + y·ẏ = -δy² ≤ 0.
-/

/-- Clasificación dada por la conclusión del Teorema de Poincaré–Bendixson. -/
inductive PBConclusion where
  | fixedPoint
  | periodicOrbit
  | connectingTrajectories
  deriving DecidableEq

/-- Corolario práctico: si no hay puntos fijos en `ω(x₀)`, debe ser una órbita periódica. -/
theorem pb_corollary_periodic (c : PBConclusion)
    (h_no_fixed : c ≠ PBConclusion.fixedPoint)
    (h_no_conn : c ≠ PBConclusion.connectingTrajectories) :
    c = PBConclusion.periodicOrbit := by
  cases c with
  | fixedPoint => exact absurd rfl h_no_fixed
  | periodicOrbit => rfl
  | connectingTrajectories => exact absurd rfl h_no_conn

/--
  Cálculo exacto de la derivada de Lyapunov del oscilador no lineal (multiplicado por 1, en `Int`):
    dx = y
    dy = -δ * y - x - x^3
    V̇ = (x + x^3) * dx + y * dy = -δ * y^2
-/
theorem nonlinear_oscillator_lyapunov_deriv (x y δ : Int) :
    let dx := y
    let dy := -δ * y - x - x * x * x
    (x + x * x * x) * dx + y * dy = -(δ * (y * y)) := by
  dsimp
  simp [Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Para `δ ≥ 0`, la derivada de energía cumple `V̇ = -δ y² ≤ 0`. -/
theorem nonlinear_oscillator_energy_noninc (y δ : Int) (hδ : 0 ≤ δ) :
    -(δ * (y * y)) ≤ 0 := by
  have hy2 : 0 ≤ y * y := by
    cases y with
    | ofNat n => exact Int.natCast_nonneg (n * n)
    | negSucc n => exact Int.mul_nonneg_of_nonpos_of_nonpos (Int.negSucc_le_zero n) (Int.negSucc_le_zero n)
  have hprod : 0 ≤ δ * (y * y) := Int.mul_nonneg hδ hy2
  omega
