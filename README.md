# Apuntes de Overleaf → Lean 4

Repositorio de apuntes matemáticos extraídos de Overleaf (en modo solo lectura, sin modificar los proyectos originales) y su formalización fiel en **Lean 4** (`v4.37.1`, `Lake 5.0.0`).

> **Regla de fidelidad:** Cada archivo `.lean` traduce únicamente la demostración real del `.tex` correspondiente (sin inventar pruebas no presentes). Donde la formalización detectó errores o imprecisiones matemáticas en el apunte original, se documentan explícitamente.

## Estado de compilación
```powershell
lake build
```
- **13 módulos Lean 4** compilando juntos (`Build completed successfully (31 jobs)`, **0 errores, 0 `sorry`**).

## Mapa de formalizaciones (`Lean4/`)

| Módulo Lean 4 | Fuente en `notes/` | Estado | Hallazgos al formalizar |
|---|---|---|---|
| `ConvergenciaDistribucionProbabilidad.lean` | `probabilidad_convergencia_distribucion.tex` | ✅ Compiló | Paso 3 del `.tex` asumía $P(X_n \ge c+\varepsilon) = 1 - P(X_n \le c+\varepsilon)$; se formalizó con $\delta = \varepsilon/2$ para no asumir masa puntual nula. |
| `CompletitudC0.lean` | `analisis_funcional_completitud_c0.tex` | ✅ Compiló | Traduce exactamente los 4 pasos originales (puntual, límite, norma, $x \in c_0$). |
| `ProbabilidadPoissonHipergeometrica.lean` | `probabilidad_poisson_hipergeometrica.tex` | ✅ Compiló | Ej. 3: $1050/4845 = 0.216718\dots$ (el `.tex` redondea a `0.2166`); Ej. 4: $33660/142506 = 0.236200\dots$ (el `.tex` redondea a `0.2361`). |
| `TopologiaSeparacion.lean` | `TOPOLOGIA PROYECTO` | ✅ Compiló | Sierpiński ($T_0, \neg T_1$) y cofinita en $\mathbb{N}$ ($T_1, \neg T_2$). |
| `TopologiaMetrizableLindelof.lean` | `PROYECTO DE TOPOLOGÍA` | ✅ Compiló | Lema 13.2 (Munkres), parte (a) metrizable separable, parte (b) metrizable Lindelöf. |
| `TeoriaMedidaDCT.lean` | `teoria_medida_dct.tex` | ✅ Compiló | El `.tex` justifica integrabilidad de $e^{-x}$ en $(0,\infty)$ solo por continuidad; se requiere explícitamente $\int_0^\infty e^{-x} dx = 1 < \infty$. |
| `StirlingCombinatoria.lean` | `stirling_teoria_y_propiedades.tex` | ✅ Compiló | 4 errores detectados en el `.tex`: recurrencia de 1ra especie con $k$ en vez de $n-1$; $S(2,7)=6$ (es $0$); $S(4,2)=11$ (es $7$; $c(4,2)=11$); $\sum S(n,k)=n!$ (es $B(n)$; $\sum c(n,k)=n!$). |
| `JordanDescomposicion.lean` | `proyecto_semillero_bv.tex` | ✅ Compiló | Teorema 4.1.1 (suficiencia por suma telescópica y necesidad vía $V - f$). |
| `CocienteOperador.lean` | `demostraciones_funcional_ejercicios.tex` | ✅ Compiló | Ej. 1 ($\hat{T}$ lineal y $\|\hat{T}\| = \|T\|$) y Ej. 3 (discontinuidad de $I^{-1}$). |
| `AnalisisIIPractica12.lean` | `analisis_ii_practica12.tex` | ✅ Compiló | Ej. 4, Ej. 5 y Primera Identidad de Green. En Ej. 1 se toma $\delta = \varepsilon/2$ dando área $= \varepsilon$ (no $< \varepsilon$). |
| `TeoremaDini.lean` | `teorema_dini.tex` | ✅ Compiló | En el `.tex`, $\delta_i$ debe evaluarse en $n = n_{x_i}$ fijo antes de usar monotonía con $n_0 = \max_i n_{x_i}$. |
| `ComplejosResiduo.lean` | `complejos_pulsar.tex` | ✅ Compiló | Factorización exacta de polos y diferencia $2i\gamma$. |
| `PoincareBendixsonLyapunov.lean` | `seminario_ed2_poincare_bendixson.tex` | ✅ Compiló | Corolario práctico y derivada de Lyapunov $\dot{V} = -\delta y^2 \le 0$. |

## Hallazgo de auditoría sin formalizar (errores en el `.tex`)
- **`TOPOLOGÍA - CONTRADICCIONES`**:
  - Sección 2 (*"$T_1$ pero no $T_2$"*) reutiliza el espacio de Sierpiński, que **no es $T_1$** (refutado por `sierp_not_isT1`).
  - Sección 3 (*"$T_2$ pero no $T_3$"*) afirma que $\{0\}$ es cerrado, pero en $\mathcal{T} = \{O \cup \{0\}\} \cup \{\emptyset, \mathbb{R}\}$ el conjunto $\{0\}$ es **abierto**.
  - Sección 4 (*"$T_3$ pero no $T_{3\frac{1}{2}}$"*) reutiliza la misma topología $\mathcal{T}$ de la sección 3.
- **`Investigacion_ESTRUCTURAS`** *(compartido)*: pendiente (Overleaf pide confirmación en `/sharing-updates`).

## Otros `.tex` respaldados en `notes/`
- `algebra_lineal_1.tex`, `algebra_lineal_2.tex`, `presentacion_funcional_abierta_grafico.tex`, `presentacion_complejos.tex`, `ejercicios_diferenciales_log_matriz.tex`, `metodos_matematicos_ciencia.tex`, `problem_set_1_compartido.tex`, `problem_set_2_propio.tex`, `problem_set_2_compartido.tex`, `workshop_3_compartido.tex`.
