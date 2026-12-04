# Percolación por enlaces en la red kagome

**English submission for Physics Commons.** [Result, proof outline and CPU reproduction](submission/README.md) · [Recorded verification output](check_output.txt)

El [certificado del hito de PC-842 y la estrategia hacia el valor exacto](PC-842-estrategia.md) dan \(0.523680<p_c<0.525534\) mediante comparación de conexiones entre dos extremos. El valor exacto sigue abierto. Los siguientes resultados documentan la etapa inicial que permitió elegir el criterio de comparación.

## Primera versión reproducible

La versión `v0.2.0` construye en Lean las medidas de probabilidad de los enlaces físicos de ambas redes. A partir de la fase publicada de martini en dos puntos, el teorema da **0.523680100 ≤ p_c ≤ 0.525533999** para kagome. Las instrucciones permiten reproducir el certificado en CPU y contrastar los resultados exactos con los dos verificadores Python. [Demostración y reproducción](formal/README.md)

La etiqueta Git `v0.1.0` identifica el código y los datos del certificado del 4 de diciembre de 2026. Physics Commons aceptó el problema propuesto por José Manuel Nápoles-Duarte. La demostración de las cotas está pendiente de revisión externa. [Ficha de PC-842](https://github.com/OpenRSI-Foundation/physics-commons/issues/89#issuecomment-7397277099)

Para reproducir esta versión desde una copia del repositorio se necesita Python 3.9 o posterior con la biblioteca estándar.

```sh
git switch --detach v0.1.0
python3 -B rigorous/wired_compare.py
python3 -B rigorous/verify_wired_cuts.py
python3 -B -m unittest discover -s rigorous -p 'test*.py'
```

La [salida de referencia](rigorous/wired_results.json) contiene los parámetros, los márgenes racionales y el cableado exterior que alcanza cada mínimo. Las siguientes versiones podrán compararse con esta etiqueta aunque avance la rama principal.

## Resultados del piloto

| Cantidad | Resultado | Alcance |
|---|---:|---|
| Comparación de una celda, con los dos valores de referencia de 2015 | \(0.5223943548\leq p_c\leq0.5267494743\) | Dos desigualdades para la red infinita, verificadas con aritmética racional y el teorema de sustitución publicado. |
| Intervalo publicado por Wierman en 2017 | \(0.522551<p_c<0.526490\) | Referencia bibliográfica más fuerte que la reproducción anterior. |
| Raíz del polinomio crítico periódico de 6 enlaces | \(0.524429717521274793\ldots\) | Raíz aislada en un intervalo de ancho \(10^{-18}\) para esta base finita. |
| Raíz del polinomio crítico periódico de 24 enlaces | \(0.524406723188231819\ldots\) | Mismo criterio para una segunda base finita. |
| Comparación de una celda en \(p=0.5260\) | Ningún punto de la curva crítica martini da la dominación requerida | Certificado racional para la celda de seis terminales de la figura 3 de 2015. |

El cálculo de las dos bases periódicas reproduce los coeficientes completos de los polinomios de Scullard, con el signo correspondiente a la convención del programa. La estimación publicada para la red infinita, \(0.52440499916744820(1)\), proviene de una extrapolación con bases mayores. Acotar cada raíz de una base finita controla exclusivamente su error numérico. [Polinomios de las bases finitas](https://arxiv.org/abs/1111.1061) · [Estimación extrapolada, ecuación 1 y tabla I para las referencias](https://arxiv.org/pdf/1910.12376)

## Qué excluye el certificado de una celda

La sustitución compara dos celdas con seis terminales de borde, numerados del 1 al 6 en orden cíclico. Para deducir una cota superior de esta manera, la celda kagome a probabilidad \(p\) debe conectar sus terminales al menos tan bien como la celda martini de referencia para **todo suceso creciente de conectividad**. Un suceso es creciente si abrir más enlaces conserva su ocurrencia. Enumeramos las \(2^{18}\) configuraciones de enlaces de cada celda y obtuvimos las mismas 129 particiones de borde con probabilidad positiva en el interior del espacio de parámetros. La descomposición de las redes infinitas y el teorema que permite aplicar la comparación se toman del artículo original. [Wierman, Yu y Huang, figura 3 y sección 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p52/pdf/)

En la referencia martini, \(s\) es la probabilidad de cada brazo de estrella y \(t\) la de cada enlace del triángulo. Su curva crítica cumple

\[
F(s,t)=2s^3t^3-3s^3t^2-3s^2t^3+3s^2t^2+3s^2t-1=0.
\]

La función es creciente en ambas coordenadas en el interior del cuadrado unitario. Se puede ver escribiendo \(F\) como la probabilidad de conectar los tres terminales de un generador menos la probabilidad de que todos estén separados. Por tanto, en una franja \(l\le s\le h\), una esquina racional \((l,t_-)\) con \(F(h,t_-)<0\) queda por debajo de cada punto crítico de la franja en ambas coordenadas. Para descartar esa franja basta encontrar un suceso cuya probabilidad en esa esquina ya supere la de kagome en \(p=263/500\).

El certificado cubre \([0,1]\) con **28 intervalos adyacentes**. En dos, \(F(h,1)<0\) excluye cualquier punto crítico. Los otros 26 se verifican con tres sucesos. En el primero, el terminal 1 conecta con algún otro terminal dentro de la celda. En el segundo, lo hace el terminal 2. En el tercero, al menos uno de los terminales 1, 2 o 6 conecta con algún otro. El menor exceso certificado de probabilidad martini sobre kagome entre las 26 esquinas supera **1/50 000**.

Así, variar \(s,t\) en toda la curva crítica de esta referencia y conservar esta celda nunca permite demostrar la cota objetivo por dominación de las particiones de borde. La etapa siguiente conservó la celda y cambió el suceso que se compara, como se describe en el certificado de PC-842.

## Reproducción

Desde este directorio, con Python 3.9 o posterior y la biblioteca estándar:

```sh
python3 -B rigorous/substitution.py
python3 -B -m unittest discover -s rigorous -p test_substitution.py -v
python3 -B rigorous/reference_family.py
python3 -B rigorous/verify_certificate.py
python3 -B check_torus.py
```

El generador del certificado enumera subconjuntos de enlaces. El verificador independiente combina las cinco particiones posibles de cada grupo de tres terminales y reconstruye las probabilidades con enteros y fracciones. Comprueba la cobertura sin huecos, los signos del polinomio crítico y las desigualdades estrictas de cada franja. Para regenerar el certificado en la salida estándar se puede ejecutar `python3 -B rigorous/reference_family.py --json`.

El enunciado en inglés para Physics Commons está en [physics_commons_submission.txt](physics_commons_submission.txt). La contribución histórica corresponde a las fuentes citadas. El papel propuesto para José Manuel Nápoles-Duarte es formular el desafío para el catálogo con un hito cuantitativo verificable. [Problema abierto en la literatura](https://arxiv.org/abs/2009.01913) · [Cotas de 2017](https://doi.org/10.1088/1751-8121/aa76f0)
