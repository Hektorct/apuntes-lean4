/-
  Análisis Funcional: Completitud del espacio c₀.
  Traducción fiel de `notes/analisis_funcional_completitud_c0.tex`.

  Pasos de la demostración original:
    1. Convergencia puntual: para cada n fijo, (x^{(k)}_n)_k es de Cauchy en ℝ,
       pues |x^{(k)}_n - x^{(m)}_n| ≤ ‖x^{(k)} - x^{(m)}‖_∞ < ε.
       Como ℝ es completo, existe x_n = lim_{k → ∞} x^{(k)}_n.
    2. Construcción del límite: x := (x_n)_{n ∈ ℕ}.
    3. Convergencia en norma: para k, m ≥ N₁, |x^{(k)}_n - x^{(m)}_n| < ε;
       tomando m → ∞ se obtiene |x^{(k)}_n - x_n| ≤ ε para todo n,
       y por tanto ‖x^{(k)} - x‖_∞ ≤ ε.
    4. Pertenencia a c₀: fijando k tal que ‖x^{(k)} - x‖_∞ < ε/2 y usando x^{(k)} ∈ c₀,
       existe N_k tal que |x^{(k)}_n| < ε/2 para n ≥ N_k.
       Luego |x_n| ≤ |x_n - x^{(k)}_n| + |x^{(k)}_n| < ε/2 + ε/2 = ε.
-/

/-- Estructura mínima de un cuerpo ordenado completo (modelo de ℝ) en Lean 4 puro. -/
structure CompleteReal (R : Type) where
  zero : R
  add : R → R → R
  sub : R → R → R
  half : R → R
  le : R → R → Prop
  lt : R → R → Prop
  abs : R → R
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ {a b c}, lt a b → le b c → lt a c
  half_pos : ∀ {ε}, lt zero ε → lt zero (half ε)
  half_lt : ∀ {ε}, lt zero ε → lt (half ε) ε
  add_halves : ∀ ε, add (half ε) (half ε) = ε
  add_lt_add : ∀ {a b c d}, lt a b → lt c d → lt (add a c) (add b d)
  abs_sub_comm : ∀ a b, abs (sub a b) = abs (sub b a)
  abs_sub_zero : ∀ a, abs (sub a zero) = abs a
  abs_triangle : ∀ a b c, le (abs (sub a c)) (add (abs (sub a b)) (abs (sub b c)))
  /-- Completitud de ℝ: toda sucesión de Cauchy converge. -/
  complete : ∀ (a : Nat → R),
    (∀ ε, lt zero ε → ∃ N, ∀ k m, k ≥ N → m ≥ N → lt (abs (sub (a k) (a m))) ε) →
    ∃ L, ∀ ε, lt zero ε → ∃ N, ∀ k, k ≥ N → lt (abs (sub (a k) L)) ε
  /-- Si a_m → L y |y - a_m| ≤ ε para todo m ≥ N, entonces |y - L| ≤ ε. -/
  le_of_tendsto_abs_sub : ∀ {y L ε : R} (a : Nat → R),
    (∀ η, lt zero η → ∃ M, ∀ m, m ≥ M → lt (abs (sub (a m) L)) η) →
    (∃ N, ∀ m, m ≥ N → le (abs (sub y (a m))) ε) →
    le (abs (sub y L)) ε
  le_of_lt : ∀ {a b}, lt a b → le a b

/-- Convergencia ε–N de una sucesión real `a : ℕ → R` hacia `L`. -/
def TendstoR {R : Type} (ℝ : CompleteReal R) (a : Nat → R) (L : R) : Prop :=
  ∀ ε, ℝ.lt ℝ.zero ε → ∃ N, ∀ n, n ≥ N → ℝ.lt (ℝ.abs (ℝ.sub (a n) L)) ε

/-- Definición del espacio `c₀ = { x : ℕ → R | lim_{n → ∞} x_n = 0 }`. -/
def InC0 {R : Type} (ℝ : CompleteReal R) (x : Nat → R) : Prop :=
  TendstoR ℝ x ℝ.zero

/-- Cota superior uniforme de la norma del supremo: `‖x - y‖_∞ ≤ M` equivale a `∀ n, |x_n - y_n| ≤ M`. -/
def SupNormLe {R : Type} (ℝ : CompleteReal R) (x y : Nat → R) (M : R) : Prop :=
  ∀ n : Nat, ℝ.le (ℝ.abs (ℝ.sub (x n) (y n))) M

/-- Sucesión de Cauchy en `c₀` con respecto a la norma del supremo `‖·‖_∞`. -/
def CauchyInC0 {R : Type} (ℝ : CompleteReal R) (seq : Nat → Nat → R) : Prop :=
  (∀ k, InC0 ℝ (seq k)) ∧
  (∀ ε, ℝ.lt ℝ.zero ε → ∃ N, ∀ k m, k ≥ N → m ≥ N →
    ∀ n : Nat, ℝ.lt (ℝ.abs (ℝ.sub (seq k n) (seq m n))) ε)

/-- Convergencia en norma del supremo: `‖x^{(k)} - x‖_∞ → 0`. -/
def TendstoSupNorm {R : Type} (ℝ : CompleteReal R) (seq : Nat → Nat → R) (x : Nat → R) : Prop :=
  ∀ ε, ℝ.lt ℝ.zero ε → ∃ N, ∀ k, k ≥ N → SupNormLe ℝ (seq k) x ε

/--
  Teorema (`c0_complete`):
  Toda sucesión de Cauchy en `c₀` converge en norma del supremo a un elemento `x ∈ c₀`.
-/
theorem c0_complete {R : Type} (ℝ : CompleteReal R)
    (seq : Nat → Nat → R) (h : CauchyInC0 ℝ seq) :
    ∃ x : Nat → R, InC0 ℝ x ∧ TendstoSupNorm ℝ seq x := by
  obtain ⟨h_in_c0, h_cauchy⟩ := h
  -- Paso 1: Convergencia puntual para cada n ∈ ℕ
  have h_ptwise : ∀ n : Nat, ∃ L : R, TendstoR ℝ (fun k => seq k n) L := by
    intro n
    apply ℝ.complete (fun k => seq k n)
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy ε hε
    exact ⟨N, fun k m hk hm => hN k m hk hm n⟩
  -- Paso 2: Construcción del límite x = (x_n)_{n ∈ ℕ}
  let x : Nat → R := fun n => Classical.choose (h_ptwise n)
  have hx : ∀ n : Nat, TendstoR ℝ (fun k => seq k n) (x n) :=
    fun n => Classical.choose_spec (h_ptwise n)
  -- Paso 3: Convergencia en norma ‖x^{(k)} - x‖_∞ ≤ ε para k ≥ N₁
  have h_norm : TendstoSupNorm ℝ seq x := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := h_cauchy ε hε
    refine ⟨N₁, fun k hk n => ?_⟩
    exact ℝ.le_of_tendsto_abs_sub (fun m => seq m n) (hx n)
      ⟨N₁, fun m hm => ℝ.le_of_lt (hN₁ k m hk hm n)⟩
  -- Paso 4: Pertenencia a c₀ (x_n → 0)
  have h_x_in_c0 : InC0 ℝ x := by
    intro ε hε
    have hε2 : ℝ.lt ℝ.zero (ℝ.half ε) := ℝ.half_pos hε
    -- Fijamos k tal que ‖x^{(k)} - x‖_∞ ≤ ε/2 (tomando ε/4 < ε/2 para obtener desigualdad estricta)
    obtain ⟨N₁, hN₁⟩ := h_norm (ℝ.half (ℝ.half ε)) (ℝ.half_pos hε2)
    have h_k_close : ∀ n : Nat, ℝ.lt (ℝ.abs (ℝ.sub (x n) (seq N₁ n))) (ℝ.half ε) := by
      intro n
      have h_le := hN₁ N₁ (Nat.le_refl N₁) n
      rw [ℝ.abs_sub_comm] at h_le
      exact ℝ.lt_of_le_of_lt h_le (ℝ.half_lt hε2)
    -- Como x^{(N₁)} ∈ c₀, existe N_k tal que |x^{(N₁)}_n| < ε/2 para n ≥ N_k
    obtain ⟨Nk, hNk⟩ := h_in_c0 N₁ (ℝ.half ε) hε2
    refine ⟨Nk, fun n hn => ?_⟩
    have h1 : ℝ.lt (ℝ.abs (ℝ.sub (x n) (seq N₁ n))) (ℝ.half ε) := h_k_close n
    have h2 : ℝ.lt (ℝ.abs (ℝ.sub (seq N₁ n) ℝ.zero)) (ℝ.half ε) := hNk n hn
    have h_tri : ℝ.le (ℝ.abs (ℝ.sub (x n) ℝ.zero))
        (ℝ.add (ℝ.abs (ℝ.sub (x n) (seq N₁ n))) (ℝ.abs (ℝ.sub (seq N₁ n) ℝ.zero))) :=
      ℝ.abs_triangle (x n) (seq N₁ n) ℝ.zero
    have h_sum : ℝ.lt
        (ℝ.add (ℝ.abs (ℝ.sub (x n) (seq N₁ n))) (ℝ.abs (ℝ.sub (seq N₁ n) ℝ.zero))) ε := by
      have := ℝ.add_lt_add h1 h2
      rwa [ℝ.add_halves ε] at this
    exact ℝ.lt_of_le_of_lt h_tri h_sum
  exact ⟨x, h_x_in_c0, h_norm⟩
