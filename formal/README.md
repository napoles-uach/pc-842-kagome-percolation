# Certificado formal de las cotas de PC-842

Para percolación independiente por enlaces en kagome, la comparación con martini da el intervalo propuesto **0.523680 < p_c < 0.525534**. Los decimales de entrada son racionales exactos. El valor exacto del umbral sigue abierto.

## Datos reproducidos

| Finalidad | p de kagome | s de los brazos | t de los triángulos | Menor margen local | F de martini |
|---|---:|---:|---:|---:|---:|
| Hito original | 0.526000000 | 0.80800 | 0.524300 | 7.08118077623 × 10⁻⁴ | +3.60569699696 × 10⁻⁵ |
| Extremo superior | 0.525534000 | 0.80800 | 0.524278 | 1.31096234369 × 10⁻⁷ | +6.85427092871 × 10⁻⁷ |
| Extremo inferior | 0.523680000 | 0.80796 | 0.524330 | 1.12539169646 × 10⁻⁵ | −7.18342305872 × 10⁻⁷ |
| Testigo interior superior | 0.525533999 | 0.80800 | 0.524278 | 1.29538148000 × 10⁻⁷ | +6.85427092871 × 10⁻⁷ |
| Testigo interior inferior | 0.523680100 | 0.80796 | 0.524330 | 1.10482068305 × 10⁻⁵ | −7.18342305872 × 10⁻⁷ |

El margen es la probabilidad de conexión en kagome menos la de martini para las filas superiores, y la diferencia inversa para las inferiores. Cada fila comprende 203 particiones exteriores y 856 pares de bloques marcados. El programa calcula las masas de las 129 particiones internas alcanzables a partir de 18 enlaces independientes. Compara enteros de precisión arbitraria con denominador común `(10^9)^18`. La tabla redondea los cocientes para su lectura.

Los testigos hacen explícita la estrictitud. La referencia martini percola en la fila superior interior y la comparación transfiere esa fase a kagome en 0.525533999. Para la fila inferior interior, martini es subcrítica y la comparación excluye percolación en kagome en 0.523680100. Por monotonía e ínfimo, **0.523680100 ≤ p_c ≤ 0.525533999**. Ambas desigualdades implican el intervalo estricto de la primera versión. Los desplazamientos se eligieron para comprobar los extremos originales.

## De la celda al plano

1. **Geometría.** En coordenadas enteras se eliminan los puntos de la subred par-par y se conservan los enlaces entre primeros vecinos. Los centros de hexágonos de un mismo color dan una cobertura por celdas que se tocan por sus puntas. Lean comprueba la unicidad de la celda de cada enlace, los 18 enlaces utilizados en el programa y el isomorfismo entre martini y el panal decorado, incluidos los parámetros de estrellas y triángulos. [Geometría](Geometry.lean) · [Enlaces numerados](CellBonds.lean) · [Panal decorado](Honeycomb.lean)
2. **Ley física y cableado.** Para cada enlace se suman las ramas abierta y cerrada con sus respectivas probabilidades. Lean demuestra que agrupar los resultados que tienen las mismas etiquetas de conectividad da la misma masa que enumerar las configuraciones independientes. Las etiquetas representan caminos que pueden pasar por vértices interiores. Todo cableado exterior, incluso uno que el plano no realizaría, tiene una representación en la lista. Para cada par de bloques el signo del margen calculado se traduce en una desigualdad de probabilidades. [Certificado](Certificate.lean) · [Ley de enlaces](BondLaw.lean) · [Cobertura de particiones](PartitionCoverage.lean) · [Conectividad](WiringSemantics.lean) · [Ley de cada celda física](PhysicalCells.lean)
3. **Sustitución finita.** Se fija el estado de todas las demás celdas. Si la conexión entre origen y destino depende de la celda que se sustituye, sus componentes exteriores marcan dos bloques. La unión de las conexiones exteriores e interiores recoge también los caminos que salen y reentran. La independencia permite promediar con la misma ley exterior en ambos modelos y sustituir una celda tras otra. El teorema vale para cualquier número finito de celdas e identificación de sus terminales. [Teorema para las celdas certificadas](VerifiedCell.lean) · [Construcción explícita del exterior](FiniteLayout.lean)
4. **Agotamiento.** Se toman cajas finitas crecientes de centros de color cero. Sus terminales de salida se comparten con centros omitidos. El primer cruce de una frontera permite identificar la probabilidad de escape con la del suceso finito cableado. La continuidad de las probabilidades en esta sucesión decreciente se deriva de la aditividad numerable. Para cada configuración de enlaces, la infinitud de la componente física desde el origen equivale a la de su proyección sobre los terminales. [Cajas y fronteras](KagomeWindows.lean) · [Paso al límite](MeasureExhaustion.lean) · [Componentes físicas](PhysicalInfinity.lean)
5. **Hipótesis probabilísticas y umbral.** La independencia de las celdas determina la probabilidad de observar una configuración concreta en una ventana como producto de masas locales. El código deriva de ahí la ley de cualquier suceso de la ventana y la comparación de componentes infinitas. El teorema del umbral usa la monotonía de la percolación en el parámetro homogéneo y su definición como ínfimo. Usa como insumo publicado el lado de la transición martini identificado por el signo de F. El signo del polinomio en los cinco puntos se comprueba por reducción del núcleo de Lean. [Cilindros elementales](CylinderMass.lean) · [Teorema del umbral y sus hipótesis](Threshold.lean) · [Wierman, Yu y Huang, sección 2, figuras 3–4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p52/pdf/)

El criterio publicado de martini distingue la existencia de una componente infinita. Para aplicarlo al vértice marcado, obsérvese que la red es numerable y conexa y que ambos parámetros de cada testigo están en el interior de (0,1). Si existe una componente infinita con probabilidad positiva, algún vértice pertenece a una con probabilidad positiva. Abrir un camino finito desde el vértice marcado hasta ese vértice conserva la infinitud y tiene probabilidad positiva bajo la ley producto. En la fase subcrítica, la probabilidad es cero para todo vértice. Esto identifica las dos probabilidades que intervienen en la comparación. [Criterio de fase de martini, sección 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p52/pdf/)

## Reproducción en CPU

Con Python 3.9 o posterior y Lean 4.32.2 instalado mediante Elan, desde la raíz del repositorio:

```sh
python3 -B formal/check.py
python3 -B -m unittest discover -s rigorous -p 'test*.py' -v
```

El primer comando recompila los módulos en un directorio temporal con las advertencias tratadas como errores. A continuación contrasta el resultado de las cinco filas con los dos verificadores Python originales, uno por conectividad y otro por cortes. También coteja las tres filas históricas con las fracciones guardadas en `rigorous/wired_results.json`. La comparación de los resultados se hace entre fracciones exactas antes de imprimir los decimales.

### Medida producto real con mathlib

La extensión usa mathlib `v4.32.2` en el commit `905b95818eb32af7874a58b427f50c1711a5e96c`. Construye la medida discreta de una celda y su producto numerable mediante `Measure.infinitePi`. Identifica los marginales en todas las ventanas con las probabilidades exactas de las listas de estados. La construcción de la familia física usa también la medida uniforme real en el intervalo unitario. [Construcción de la medida](mathlib/MathlibProduct.lean) · [Comparación de los dos testigos](mathlib/MathlibThreshold.lean) · [Documentación de mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/ProductMeasure.html)

Para kagome, una variable uniforme por enlace permite abrirlo cuando su valor es menor o igual que $p$. La misma realización sirve para todos los $p$ reales del intervalo unitario. Se comprueban la independencia de los patrones en celdas distintas, la medibilidad de la componente infinita y la monotonía de su probabilidad. Cada arista geométrica tiene exactamente un índice y abre con probabilidad $p$. [Acoplamiento](mathlib/MathlibCoupling.lean) · [Correspondencia con los enlaces de la red](mathlib/MathlibBondIndex.lean)

Para martini se asigna a cada enlace su propia ley de Bernoulli, con parámetro $s$ en los brazos y $t$ en los triángulos. El producto infinito de esas celdas induce exactamente las probabilidades de las particiones certificadas y la misma probabilidad de pertenecer a una componente infinita en el grafo físico. La conexión de las dos construcciones con el ínfimo sobre $p$ real se encuentra en el teorema final. [Producto de enlaces martini](mathlib/MartiniProduct.lean) · [Identificación de los testigos kagome](mathlib/PhysicalWitness.lean) · [Teorema para el umbral físico](mathlib/KagomeThreshold.lean)

Desde la raíz del proyecto, en una máquina con Elan y Git:

```sh
mathlib_dir="$(mktemp -d)/mathlib4"
git clone --quiet --depth 1 --branch v4.32.2 https://github.com/leanprover-community/mathlib4.git "$mathlib_dir"
(cd "$mathlib_dir" && lake exe cache get \
  Mathlib/Probability/ProductMeasure.lean Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean \
  Mathlib/Tactic/FinCases.lean Mathlib/Algebra/BigOperators/Fin.lean Mathlib/Data/Fintype/BigOperators.lean)
python3 -B formal/check.py --mathlib "$mathlib_dir"
```

**Alcance de la verificación.** Las cinco evaluaciones cerradas del certificado usan `native_decide`, que confía en el compilador de Lean para calcularlas. Los argumentos de geometría, conectividad, productos y agotamiento son pruebas que comprueba el núcleo. El teorema final deja explícitas las dos aplicaciones del criterio de fase publicado de martini. Su auditoría de axiomas registra los tres fundamentos habituales de Lean y mathlib (`propext`, `Classical.choice` y `Quot.sound`) y las cinco evaluaciones nativas del certificado. La aceptación del enunciado por Physics Commons y la revisión externa de la propuesta de solución son etapas distintas. [Evaluaciones numéricas](NumericalBounds.lean) · [Versión original del certificado](../PC-842-estrategia.md)

La fórmula de fiabilidad de una red separada en dos subgrafos ofrece un antecedente para el paso finito: al fijar la partición exterior, la comparación se promedia con pesos no negativos. [Frank Simon, *Splitting the K-Terminal Reliability*, teoremas 38 y 40](https://arxiv.org/pdf/1104.3444#page=10)
