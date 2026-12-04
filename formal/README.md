# Comparación de dos terminales y paso a la red infinita

La pregunta de PC-842 es si una celda que favorece la conexión de dos bloques marcados bajo cualquier cableado exterior también favorece que un terminal llegue hasta el infinito. Para celdas independientes con el mismo conjunto de terminales e idénticas identificaciones entre celdas, la sustitución en volumen finito y el agotamiento dan una respuesta afirmativa. Los archivos Lean comprueban las piezas indicadas abajo. Los parámetros numéricos se verifican en el certificado Python de la versión `v0.1.0`.

## Demostración

Fijemos un terminal de origen y una región finita formada por celdas completas. Identifiquemos sus terminales de salida con un destino. Un camino a ese destino se detiene al visitar la primera salida, por lo que la identificación preserva el suceso que se quiere medir.

1. **Fijar el exterior de una celda.** Si origen y destino ya están conectados en el exterior, la probabilidad condicional vale uno. Si están separados y alguna de sus componentes no toca la celda, vale cero. En cualquier otro caso determinan dos bloques distintos del cableado exterior. La conexión global equivale a que estos bloques se unan al combinar el cableado con las conexiones internas. Dividir un camino en tramos interiores y exteriores demuestra la equivalencia en un sentido. Concatenar esos tramos la demuestra en el otro. Un camino puede entrar varias veces en la celda.
2. **Cambiar una celda y luego todas.** Las dos redes que se comparan en un reemplazo tienen la misma ley exterior. La independencia mantiene la ley de la celda al condicionar en ese exterior. La diferencia entre las probabilidades de conexión es una suma de diferencias condicionales con pesos exteriores no negativos. Si los términos tienen el signo requerido, cada reemplazo lo conserva. La inducción se aplica a cualquier número finito de celdas.
3. **Agotar la red.** Tomemos bolas crecientes en el grafo de adyacencia de celdas y como salidas los terminales compartidos con celdas omitidas. Todo recorrido desde el origen que sale de la región tiene un primer terminal de frontera. Las regiones son finitas y toda familia finita de celdas y sus vecinas acaba en su interior. Los sucesos de alcanzar la frontera decrecen, y su intersección es pertenecer a una componente infinita. Por continuidad desde arriba de cada medida de probabilidad, las probabilidades finitas convergen a las de percolación desde el origen. La desigualdad pasa al límite.

La independencia en el segundo paso es esencial. En una cadena, comparemos enlaces independientes de probabilidad `p` con enlaces que abren todos juntos según una sola variable de Bernoulli de parámetro `p`. Para `0 < p < 1`, cada enlace tiene la misma ley marginal en ambos modelos. La probabilidad de que el origen esté en una componente infinita vale cero en el primero y `p` en el segundo. En kagome y martini los enlaces de celdas distintas son disjuntos e independientes.

## Reproducción y alcance

Con Python 3 y la versión `leanprover/lean4:v4.32.2` disponible en Elan, ejecute desde la raíz del repositorio:

```sh
python3 -B formal/check.py
python3 -B rigorous/verify_wired_cuts.py
```

El primer comando compila los módulos con la biblioteca estándar de Lean y trata las advertencias como errores. El segundo vuelve a comprobar con aritmética racional las 856 desigualdades por terna de parámetros y el signo del polinomio de la referencia martini.

| Archivo | Afirmación comprobada por Lean |
|---|---|
| `TwoTerminal.lean` | Reemplazar todos los caminos exteriores por la relación de conectividad que inducen conserva las conexiones globales. La comparación para dos bloques marcados implica la comparación del suceso global con el exterior fijo. |
| `ProductComparison.lean` | Para leyes racionales independientes, el orden condicional se conserva al promediar sobre el producto de un número finito de celdas. |
| `NetworkComparison.lean` | Aplica la comparación entre bloques a un evento de red con la descomposición exterior especificada y obtiene el orden de sus probabilidades en ambos productos finitos. |
| `Exhaustion.lean` | En una realización fija, alcanzar fuera de cada región de un agotamiento finito creciente equivale a que ninguna lista finita contenga la componente del origen. Un camino hacia fuera admite un primer cruce de la frontera. |

La construcción de la medida producto infinita, la aplicación de la continuidad desde arriba, la identificación de las celdas periódicas concretas, la superficie crítica de martini y la traducción de los resultados Python a las hipótesis de Lean quedan fuera de esta formalización. El intervalo propuesto sigue siendo **0.523680 < p_c < 0.525534**.

## Antecedente

Los teoremas 38 y 40 de Frank Simon expresan la fiabilidad de una red finita que se separa en dos subgrafos mediante las probabilidades de las particiones en la interfaz y su unión. Al fijar terminales de origen y destino, esta identidad explica por qué basta comparar las probabilidades condicionales coordenada por coordenada para realizar un reemplazo. Es un antecedente de la parte finita. La aplicación a las celdas kagome–martini utiliza además el certificado y el paso al límite. [Simon, *Splitting the K-Terminal Reliability*, teoremas 38 y 40](https://arxiv.org/pdf/1104.3444#page=10) · [Wierman, Yu y Huang, sección 2 y figuras 3–4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p52/pdf/)
