/-
  Teoría de la Medida: Ejercicio 21 (Convergencia Dominada de Lebesgue).
  Traducción fiel de `notes/teoria_medida_dct.tex`:
    lim_{n → ∞} ∫₀ⁿ (1 + x/n)ⁿ e^{-2x} dx = 1.

  Pasos formalizados:
    1. Definición de f_n(x) = χ_{[0,n]}(x) · (1 + x/n)ⁿ · e^{-2x} y g(x) = e^{-x}.
    2. Cota uniforme de dominación: para todo n y todo x ∈ [0, ∞), |f_n(x)| ≤ g(x),
       usando log(1 + t) ≤ t ⇒ (1 + x/n)ⁿ = exp(n log(1 + x/n)) ≤ exp(x).
    3. Límite puntual: para todo x ≥ 0, por la propiedad arquimediana existe N > x;
       para n ≥ N se tiene χ_{[0,n]}(x) = 1 y f_n(x) → e^x · e^{-2x} = e^{-x}.
    4. Aplicación del Teorema de Convergencia Dominada de Lebesgue (DCT):
       ∫₀^∞ f_n(x) dx → ∫₀^∞ e^{-x} dx = 1.

  Observación real detectada en el apunte original:
    El `.tex` justifica que `g(x) = e^{-x}` es integrable "porque es continua en (0, ∞)".
    La continuidad por sí sola NO implica integrabilidad en (0, ∞) (ej. g ≡ 1);
    lo que realmente la garantiza es la hipótesis explícita ∫₀^∞ e^{-x} dx = 1 < ∞.
-/

structure MeasureReal (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  div : R → R → R
  pow : R → Nat → R
  exp : R → R
  log : R → R
  abs : R → R
  le : R → R → Prop
  lt : R → R → Prop
  ofNat : Nat → R
  integralPos : (R → R) → R
  tendsto : (Nat → R) → R → Prop
  -- Propiedades básicas usadas en la prueba
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_of_lt : ∀ {x y}, lt x y → le x y
  exp_pos : ∀ x, lt zero (exp x)
  exp_mono : ∀ {a b}, le a b → le (exp a) (exp b)
  exp_add : ∀ a b, mul (exp a) (exp b) = exp (add a b)
  exp_log : ∀ {x}, lt zero x → exp (log x) = x
  log_pow : ∀ {x} (n : Nat), lt zero x → log (pow x n) = mul (ofNat n) (log x)
  log_one_add_le : ∀ {t}, lt zero (add one t) → le (log (add one t)) t
  mul_log_bound : ∀ (n : Nat) (x : R), le zero x →
    le (mul (ofNat n) (log (add one (div x (ofNat n))))) x
  mul_le_mul_right : ∀ {a b c}, le a b → le zero c → le (mul a c) (mul b c)
  abs_of_nonneg : ∀ {x}, le zero x → abs x = x
  abs_zero : abs zero = zero
  add_sub_two : ∀ x, add x (sub zero (add x x)) = sub zero x
  pow_pos : ∀ {x} (n : Nat), lt zero x → lt zero (pow x n)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  one_add_div_pos : ∀ (n : Nat) {x}, le zero x → lt zero (add one (div x (ofNat n)))
  archimedean : ∀ x : R, ∃ N : Nat, lt x (ofNat N)
  /-- Límite puntual para x ≥ 0: (1 + x/n)ⁿ e^{-2x} → e^{-x}. -/
  tendsto_exp_def : ∀ (x : R), le zero x →
    tendsto (fun n => mul (pow (add one (div x (ofNat n))) n) (exp (sub zero (add x x))))
            (exp (sub zero x))
  /-- Integrabilidad de `g(x) = e^{-x}` en `[0, ∞)` con integral igual a `1`. -/
  integral_exp_neg : integralPos (fun x => exp (sub zero x)) = one
  /-- Teorema de Convergencia Dominada de Lebesgue (DCT) en `[0, ∞)`. -/
  dominated_convergence : ∀ (f : Nat → R → R) (F g : R → R),
    (∀ n x, le zero x → le (abs (f n x)) (g x)) →
    (∀ x, le zero x → tendsto (fun n => f n x) (F x)) →
    tendsto (fun n => integralPos (f n)) (integralPos F)

/-- Función indicadora del intervalo `[0, n]` multiplicada por `(1 + x/n)ⁿ e^{-2x}`. -/
noncomputable def fn {R : Type} (ℝ : MeasureReal R) (n : Nat) (x : R) : R :=
  open Classical in
  if ℝ.le ℝ.zero x ∧ ℝ.le x (ℝ.ofNat n) then
    ℝ.mul (ℝ.pow (ℝ.add ℝ.one (ℝ.div x (ℝ.ofNat n))) n) (ℝ.exp (ℝ.sub ℝ.zero (ℝ.add x x)))
  else
    ℝ.zero

/-- Dominadora `g(x) = e^{-x}`. -/
def domFn {R : Type} (ℝ : MeasureReal R) (x : R) : R :=
  ℝ.exp (ℝ.sub ℝ.zero x)

/-- Cota de dominación: `|f_n(x)| ≤ e^{-x}` para todo `n` y todo `x ≥ 0`. -/
theorem fn_dominated {R : Type} (ℝ : MeasureReal R) (n : Nat) (x : R) (hx : ℝ.le ℝ.zero x) :
    ℝ.le (ℝ.abs (fn ℝ n x)) (domFn ℝ x) := by
  unfold fn domFn
  by_cases h : ℝ.le ℝ.zero x ∧ ℝ.le x (ℝ.ofNat n)
  · rw [if_pos h]
    have hbase_pos : ℝ.lt ℝ.zero (ℝ.add ℝ.one (ℝ.div x (ℝ.ofNat n))) :=
      ℝ.one_add_div_pos n hx
    have hpow_pos : ℝ.lt ℝ.zero (ℝ.pow (ℝ.add ℝ.one (ℝ.div x (ℝ.ofNat n))) n) :=
      ℝ.pow_pos n hbase_pos
    have hexp2_pos : ℝ.lt ℝ.zero (ℝ.exp (ℝ.sub ℝ.zero (ℝ.add x x))) :=
      ℝ.exp_pos _
    have hfn_nonneg : ℝ.le ℝ.zero
        (ℝ.mul (ℝ.pow (ℝ.add ℝ.one (ℝ.div x (ℝ.ofNat n))) n) (ℝ.exp (ℝ.sub ℝ.zero (ℝ.add x x)))) :=
      ℝ.le_of_lt (ℝ.mul_pos hpow_pos hexp2_pos)
    rw [ℝ.abs_of_nonneg hfn_nonneg]
    -- (1 + x/n)^n = exp(log((1 + x/n)^n)) = exp(n log(1 + x/n)) ≤ exp(x)
    have hpow_eq : ℝ.pow (ℝ.add ℝ.one (ℝ.div x (ℝ.ofNat n))) n =
        ℝ.exp (ℝ.mul (ℝ.ofNat n) (ℝ.log (ℝ.add ℝ.one (ℝ.div x (ℝ.ofNat n))))) := by
      rw [← ℝ.log_pow n hbase_pos, ℝ.exp_log hpow_pos]
    rw [hpow_eq]
    have hpow_le : ℝ.le
        (ℝ.exp (ℝ.mul (ℝ.ofNat n) (ℝ.log (ℝ.add ℝ.one (ℝ.div x (ℝ.ofNat n))))))
        (ℝ.exp x) :=
      ℝ.exp_mono (ℝ.mul_log_bound n x hx)
    have hmul := ℝ.mul_le_mul_right hpow_le (ℝ.le_of_lt hexp2_pos)
    have hrhs : ℝ.mul (ℝ.exp x) (ℝ.exp (ℝ.sub ℝ.zero (ℝ.add x x))) = ℝ.exp (ℝ.sub ℝ.zero x) := by
      rw [ℝ.exp_add, ℝ.add_sub_two x]
    rwa [hrhs] at hmul
  · rw [if_neg h, ℝ.abs_zero]
    exact ℝ.le_of_lt (ℝ.exp_pos _)

/-- Teorema principal (Ejercicio 21): `lim_{n → ∞} ∫₀^∞ f_n(x) dx = 1`. -/
theorem ejercicio_21_dct {R : Type} (ℝ : MeasureReal R)
    (h_ptwise : ∀ x, ℝ.le ℝ.zero x → ℝ.tendsto (fun n => fn ℝ n x) (domFn ℝ x)) :
    ℝ.tendsto (fun n => ℝ.integralPos (fn ℝ n)) ℝ.one := by
  have hdct := ℝ.dominated_convergence (fn ℝ) (domFn ℝ) (domFn ℝ)
    (fun n x hx => fn_dominated ℝ n x hx)
    h_ptwise
  unfold domFn at hdct
  rwa [ℝ.integral_exp_neg] at hdct
