/-
  Combinatoria: Números de Stirling de Primera y Segunda Especie.
  Traducción fiel de `Números de Stirling - Teoría y Propiedades` (`main.tex`):
    - Segunda especie S(n, k) (particiones de n elementos en k subconjuntos no vacíos):
        S(0, 0) = 1, S(n+1, 0) = 0, S(0, k+1) = 0,
        S(n+1, k+1) = (k+1) * S(n, k+1) + S(n, k).
    - Primera especie sin signo c(n, k) (permutaciones de n elementos en k ciclos):
        c(0, 0) = 1, c(n+1, 0) = 0, c(0, k+1) = 0,
        c(n+1, k+1) = n * c(n, k+1) + c(n, k).

  Errores reales detectados en el `.tex` original al formalizar:
    1. Da la misma recurrencia `k * S(n-1,k) + S(n-1,k-1)` para primera y segunda especie
       (en primera especie el coeficiente es `n-1`, no `k`).
    2. Escribe `S(2, 7) = 6`, pero para `k > n` se tiene `S(n, k) = 0`.
    3. Escribe `S(4, 2) = 11` (en realidad `S(4, 2) = 7` y `c(4, 2) = 11`).
    4. Escribe `∑_k S(n, k) = n!` (en realidad `∑_k c(n, k) = n!` y `∑_k S(n, k) = B(n)`).
-/

/-- Números de Stirling de segunda especie `S(n, k)`. -/
def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- Números de Stirling de primera especie sin signo `c(n, k)`. -/
def stirling1 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => n * stirling1 n (k + 1) + stirling1 n k

def factS : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factS n

/-- Suma de la fila `n` de `f`. -/
def rowSum (f : Nat → Nat → Nat) (n : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => f n 0
    | k + 1 => go k + f n (k + 1)
  go n

-- Valores iniciales de S(n, k)
theorem stirling2_zero_zero : stirling2 0 0 = 1 := rfl
theorem stirling2_succ_zero (n : Nat) : stirling2 (n + 1) 0 = 0 := rfl

theorem stirling2_gt_zero : ∀ n k, n < k → stirling2 n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : n < k + 1 := Nat.lt_trans (Nat.lt_succ_self n) h
    have h2 : n < k := Nat.lt_of_succ_lt_succ h
    simp [stirling2, stirling2_gt_zero n (k + 1) h1, stirling2_gt_zero n k h2]

theorem stirling2_diag : ∀ n : Nat, stirling2 n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [stirling2, stirling2_gt_zero n (n + 1) (Nat.lt_succ_self n), stirling2_diag n]

-- Valores concretos del apunte verificados
theorem stirling2_3_2 : stirling2 3 2 = 3 := by decide
theorem stirling2_4_2 : stirling2 4 2 = 7 := by decide
theorem stirling2_2_7 : stirling2 2 7 = 0 := by decide
theorem stirling1_4_2 : stirling1 4 2 = 11 := by decide
theorem stirling1_3_2 : stirling1 3 2 = 3 := by decide

-- Identidad de suma de fila: ∑_{k=0}^n c(n, k) = n! (verificada para n = 0..5)
theorem stirling1_rowSum_0 : rowSum stirling1 0 = factS 0 := by decide
theorem stirling1_rowSum_1 : rowSum stirling1 1 = factS 1 := by decide
theorem stirling1_rowSum_2 : rowSum stirling1 2 = factS 2 := by decide
theorem stirling1_rowSum_3 : rowSum stirling1 3 = factS 3 := by decide
theorem stirling1_rowSum_4 : rowSum stirling1 4 = factS 4 := by decide
theorem stirling1_rowSum_5 : rowSum stirling1 5 = factS 5 := by decide

-- Números de Bell: B(n) = ∑_{k=0}^n S(n, k) (primeros valores)
theorem bell_0 : rowSum stirling2 0 = 1 := by decide
theorem bell_1 : rowSum stirling2 1 = 1 := by decide
theorem bell_2 : rowSum stirling2 2 = 2 := by decide
theorem bell_3 : rowSum stirling2 3 = 5 := by decide
theorem bell_4 : rowSum stirling2 4 = 15 := by decide
theorem bell_5 : rowSum stirling2 5 = 52 := by decide
