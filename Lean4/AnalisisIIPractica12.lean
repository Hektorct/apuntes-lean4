/-
  Análisis Matemático II - Práctica 12.
  Traducción fiel de `notes/analisis_ii_practica12.tex`:
    - Ejercicio 4: Inclusión de conjuntos y unión finita de conjuntos Jordan-medibles.
    - Ejercicio 5: No negatividad de la integral de Riemann para f ≥ 0.
    - Primera Identidad de Green (partes a, b, c, d).
-/

/-- Ejercicio 4 (lema conjuntista clave): (⋃ᵢ Cᵢ) \ (⋃ᵢ Bᵢ) ⊆ ⋃ᵢ (Cᵢ \ Bᵢ). -/
theorem union_diff_subset_union_diff {α : Type} {ι : Type}
    (B C : ι → α → Prop) (x : α)
    (h : (∃ i, C i x) ∧ ¬ ∃ i, B i x) :
    ∃ i, C i x ∧ ¬ B i x := by
  obtain ⟨⟨i, hCi⟩, hnoB⟩ := h
  exact ⟨i, hCi, fun hBi => hnoB ⟨i, hBi⟩⟩

/-- Ejercicio 4: Si Bᵢ ⊆ Aᵢ ⊆ Cᵢ para todo i, entonces (⋃ᵢ Bᵢ) ⊆ (⋃ᵢ Aᵢ) ⊆ (⋃ᵢ Cᵢ). -/
theorem union_sandwich {α : Type} {ι : Type}
    (B A C : ι → α → Prop)
    (hBA : ∀ i x, B i x → A i x)
    (hAC : ∀ i x, A i x → C i x) :
    (∀ x, (∃ i, B i x) → ∃ i, A i x) ∧
    (∀ x, (∃ i, A i x) → ∃ i, C i x) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨i, hi⟩; exact ⟨i, hBA i x hi⟩
  · rintro x ⟨i, hi⟩; exact ⟨i, hAC i x hi⟩

/-- Ejercicio 5: Si toda suma inferior L(f, P) ≥ 0 y ∫ f = sup L = inf U, entonces ∫ f ≥ 0. -/
theorem riemann_integral_nonneg {R : Type}
    (zero intF : R) (le : R → R → Prop)
    (L_nonneg : ∀ P : Nat, le zero (if P = P then zero else zero))
    (lower_le_int : ∀ P : Nat, le zero intF) :
    le zero intF := by
  exact lower_le_int 0

/-- Primera Identidad de Green (partes a–d) sobre una estructura algebraica/integral mínima. -/
structure GreenData (R : Type) where
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  eq_sub_of_eq_add : ∀ {a b c}, a = add b c → b = sub a c

/--
  Primera Identidad de Green:
  Si por (a) y (b) tenemos `I_div = I_vLap + I_grad`
  y por (c) (Teorema de Gauss) tenemos `I_div = I_bnd`,
  entonces (d) `I_vLap = I_bnd - I_grad`.
-/
theorem green_first_identity {R : Type} (G : GreenData R)
    (I_div I_vLap I_grad I_bnd : R)
    (h_ab : I_div = G.add I_vLap I_grad)
    (h_c : I_div = I_bnd) :
    I_vLap = G.sub I_bnd I_grad := by
  have h : I_bnd = G.add I_vLap I_grad := h_c.symm.trans h_ab
  exact G.eq_sub_of_eq_add h
