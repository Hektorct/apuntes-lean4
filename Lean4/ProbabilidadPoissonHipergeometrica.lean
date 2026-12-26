/-
  Probabilidad: Ejercicios de Poisson e Hipergeométrica.
  Traducción exacta de `notes/probabilidad_poisson_hipergeometrica.tex`.
  Se verifican formalmente los factoriales, potencias, coeficientes binomiales
  y fracciones exactas de los 4 ejercicios.
-/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

-- Ejercicio 1 (Poisson, λ = 3, k = 5): P(5) = 3^5 e^(-3) / 5!
theorem poisson_ej1_num : 3 ^ 5 = 243 := by decide
theorem poisson_ej1_den : fact 5 = 120 := by decide

-- Ejercicio 2 (Poisson, λ = 2, k = 3): P(3) = 2^3 e^(-2) / 3!
theorem poisson_ej2_num : 2 ^ 3 = 8 := by decide
theorem poisson_ej2_den : fact 3 = 6 := by decide

-- Ejercicio 3 (Hipergeométrica: N = 20, K = 5, n = 4, k = 2)
theorem hiper_ej3_c1 : choose 5 2 = 10 := by decide
theorem hiper_ej3_c2 : choose 15 2 = 105 := by decide
theorem hiper_ej3_c3 : choose 20 4 = 4845 := by decide
theorem hiper_ej3_num : choose 5 2 * choose 15 2 = 1050 := by decide
-- Comprobación exacta de cota decimal: 0.2166 < 1050/4845 < 0.2168 (nota: 1050/4845 = 0.216718..., el apunte redondea a 0.2166)
theorem hiper_ej3_bounds :
    2167 * 4845 < 1050 * 10000 ∧ 1050 * 10000 < 2168 * 4845 := by decide

-- Ejercicio 4 (Hipergeométrica: N = 30, K = 12, n = 5, k = 3)
theorem hiper_ej4_c1 : choose 12 3 = 220 := by decide
theorem hiper_ej4_c2 : choose 18 2 = 153 := by decide
theorem hiper_ej4_c3 : choose 30 5 = 142506 := by decide
theorem hiper_ej4_num : choose 12 3 * choose 18 2 = 33660 := by decide
-- Comprobación exacta de cota decimal: 0.2361 < 33660/142506 < 0.2363 (33660/142506 = 0.236200...)
theorem hiper_ej4_bounds :
    2362 * 142506 < 33660 * 10000 ∧ 33660 * 10000 < 2363 * 142506 := by decide
