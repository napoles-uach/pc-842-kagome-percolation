# PC-842 · Estrategia y certificado del hito intermedio

**Resultado del 4 de diciembre de 2026.** Para la percolación independiente y homogénea por enlaces en la red kagome infinita, la comparación siguiente da

\[
                   0.523680 < p_c < 0.525534 .
\]

La cota superior cumple el hito de \(p_c\le 0.5260\) planteado en PC-842. El intervalo de referencia publicado por Wierman es \((0.522551,0.526490)\), de ancho 0.003939. El intervalo obtenido aquí tiene ancho 0.001854, un 52.93 % menor. El valor exacto sigue abierto. La estimación publicada por extrapolación, \(0.52440499916744820(1)\), queda dentro del intervalo. Los certificados usan únicamente probabilidades racionales prefijadas, sin emplear esa estimación en ninguna desigualdad. El argumento y las verificaciones son locales al proyecto y quedan disponibles para revisión externa. [PC-842](https://github.com/OpenRSI-Foundation/physics-commons/issues/89) · [Cotas de Wierman](https://doi.org/10.1088/1751-8121/aa76f0) · [Estimación de Scullard y Jacobsen](https://arxiv.org/pdf/1910.12376)

## 1. Celda y modelo de referencia

Tomamos las dos celdas compatibles de Wierman, Yu y Huang, figura 3. Ambas tienen seis terminales que se identifican en el mismo orden y 18 enlaces independientes. Para la celda kagome, numeramos los terminales \(u_i\) y seis vértices interiores \(v_i\), con índices módulo seis. Hay un triángulo en cada terna \((u_i,v_{i-1},v_i)\). En la celda martini se conservan los triángulos pares y cada triángulo impar se sustituye por una estrella central de tres brazos. Los enlaces de los triángulos conservados abren con probabilidad \(t\), y los brazos con probabilidad \(s\).

Para ver el recubrimiento, se colorean con tres colores los centros de los hexágonos de kagome, que forman una red triangular, y se toma un color. Cada triángulo de kagome toca exactamente un hexágono seleccionado. Los seis triángulos que tocan cada uno forman una celda, sin compartir enlaces con las otras. La sustitución de todos los triángulos de una orientación por estrellas produce la red martini. Las celdas de ambas redes se tocan únicamente en los terminales correspondientes. [Construcción y curva crítica, secciones 2–3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p52/pdf/)

El insumo analítico sobre la red martini es su superficie crítica exacta. En el interior del cuadrado unitario,

\[
 F(s,t)=2s^3t^3-3s^3t^2-3s^2t^3+3s^2t^2+3s^2t-1 .
\]

Si \(F>0\) el modelo está en la fase supercrítica y si \(F<0\) está en la fase subcrítica. Se puede obtener \(F\) como probabilidad de conectar los tres extremos del generador triángulo-con-brazos menos la probabilidad de separarlos a todos. El teorema sobre la transición de fase es necesario para interpretar el signo. [Caso martini](https://arxiv.org/abs/cond-mat/0610813) · [Fundamento riguroso de la autodualidad](https://arxiv.org/abs/1001.4674)

## 2. Lema de sustitución para un par de extremos

Fijemos una red finita de celdas independientes y dos extremos accesibles desde el exterior de cada celda que vayamos a sustituir. Podemos identificar de antemano varios terminales con un vértice destino. Para una celda seleccionada fijamos la realización de **todos los enlaces restantes**, incluidas las identificaciones deterministas. El exterior induce una partición \(\eta\) de sus terminales. La realización interna induce otra partición \(\pi\). Si los extremos ya están unidos por el exterior, el suceso de conexión es seguro. Si sus componentes exteriores son distintas y alguna ni siquiera toca esta celda, la probabilidad condicional de conexión a través de ella es cero. En el resto de casos los extremos marcan dos clases distintas \(A,B\) de \(\eta\).

Definimos \(R(\eta,A,B)\) como la probabilidad de que \(A\) y \(B\) queden unidos en \(\eta\vee\pi\), la relación de equivalencia generada por las dos particiones. Esta unión permite que un camino abandone la celda y vuelva a entrar. Si para todos los tríos marcados se cumple \(R_K\ge R_M\), sustituir una celda martini por la kagome aumenta o conserva la probabilidad condicional de unión. La independencia mantiene intactas las leyes internas y exteriores al hacer este reemplazo. Integrando y reemplazando una celda cada vez se obtiene la misma desigualdad para dos redes finitas enteras. Con \(R_K\le R_M\) el argumento da la desigualdad inversa.

Para pasar al plano, fijamos el origen en un terminal compartido y agotamos las dos redes con uniones crecientes de las mismas celdas. Identificamos los terminales de la frontera con un único destino. Llegar a ese destino equivale a alcanzar al menos uno de los terminales de salida por un camino interno. Las probabilidades de escape tienden a la probabilidad de que el origen pertenezca a una componente infinita: toda componente finita queda eventualmente en el interior, y toda componente infinita sale de cada región. Esto vale también para orígenes de martini en la red de terminales, pues la red es conexa y todos los parámetros están entre cero y uno. La comparación con martini supercrítica prueba percolación en kagome para la cota superior. La comparación inversa con martini subcrítica excluye percolación para la inferior.

El certificado de la primera etapa descartaba un acoplamiento mucho más exigente: dominar **todo** suceso creciente de la partición. El lema solo utiliza el observable que pregunta si dos extremos se comunican en un exterior fijado. Es posible que fallen desigualdades de aquel primer criterio y que se satisfagan todas las del segundo. Existen antecedentes recientes de comparación local de conectividad en otros modelos. Aquí el paso de sustitución se demuestra para las celdas descritas. [Bäumler y colaboradores](https://arxiv.org/abs/2510.03934)

## 3. Certificado finito

Con seis terminales hay 203 particiones exteriores posibles. Si una partición tiene \(k\) clases, hay \(\binom{k}{2}\) maneras de marcar dos de ellas. En total se comprueban **856 desigualdades** por cada terna de parámetros. Incluimos incluso particiones exteriores que la geometría plana podría excluir. Todas las entradas decimales de la tabla representan racionales exactos. Los márgenes mostrados se redondean para lectura; ambos programas devuelven las fracciones completas.

| Caso | \(p\) kagome | \(s\) | \(t\) | \(F(s,t)\), aprox. | Menor margen en el sentido requerido |
|---|---:|---:|---:|---:|---:|
| Hito superior solicitado | 0.526000 | 0.808 | 0.524300 | \(+3.606\times10^{-5}\) | \(7.08118\times10^{-4}\) |
| Cota superior reforzada | 0.525534 | 0.808 | 0.524278 | \(+6.854\times10^{-7}\) | \(1.31096\times10^{-7}\) |
| Cota inferior | 0.523680 | 0.80796 | 0.524330 | \(-7.183\times10^{-7}\) | \(1.12539\times10^{-5}\) |

El margen es \(R_K-R_M\) en las dos primeras filas y \(R_M-R_K\) en la última. Por ejemplo, la primera fila por sí sola demuestra la meta de PC-842. Para las desigualdades estrictas del intervalo, se mantiene fija la referencia: las 856 diferencias son polinomios continuos en \(p\), de modo que su mínimo estrictamente positivo conserva el signo en un entorno del valor ensayado. Por tanto, kagome aún percola para algún \(p<0.525534\), y sigue sin percolar para algún \(p>0.523680\).

### Reproducción

Desde la carpeta de este proyecto, con Python 3.9 o posterior y la biblioteca estándar:

```sh
python3 -B rigorous/wired_compare.py
python3 -B rigorous/verify_wired_cuts.py
```

El primer verificador cuenta \(2^{18}\) configuraciones de enlaces por celda y une explícitamente las clases interiores y exteriores. El segundo cuenta \(5^6\) combinaciones de estados locales de triángulos o estrellas y decide si los extremos quedan desconectados buscando un corte compatible. Además, reconstruye el signo crítico por enumeración de los seis enlaces del generador martini. Utilizan implementaciones distintas de las masas, de los sucesos y de la comparación. Los dos producen el mismo mínimo racional en cada fila. La hipótesis común que merece atención en una revisión es que estas celdas, su identificación periódica y el modelo crítico publicado sean los de la sección 1.

## 4. Estrategia hacia el valor exacto

1. **Revisión externa del hito.** Entregar el lema finito, el paso al límite, el esquema de celdas, los parámetros racionales y ambos verificadores. Pedir que se compruebe especialmente la identificación de terminales en la red infinita. El resultado local es una propuesta de solución parcial; Physics Commons ha aceptado el enunciado del problema.
2. **Localizar qué impide estrechar el intervalo.** Identificar qué cableados alcanzan el menor margen y cómo cambia al mover \((s,t)\) junto a la curva crítica. Optimizar candidatos con aritmética ordinaria y verificar cada mejora con las dos implementaciones racionales. Como primeros puntos de prueba hacia el interior proponemos \(0.5238\) y \(0.5254\). Fallar en un solo punto de referencia descarta solo esa elección.
3. **Cambiar la escala si la celda se agota.** Comparar bloques de dos celdas vecinas, conservando todos sus terminales exteriores. Construir sus leyes mediante composición de las 129 particiones de cada celda. Usar primero los sucesos limitantes proyectados sobre terminales visibles; reservar la enumeración completa de cableados para candidatos que los superen. Las obstrucciones adicionales para dominación total están en `rigorous/leaf_screen.py` y `rigorous/triangle_screen.py`; su conclusión no se transfiere automáticamente al criterio de dos extremos.
4. **Criterio para resolver el problema completo.** Una fórmula propuesta necesita una demostración que identifique la transición en la red infinita. Una alternativa para caracterizar el umbral con precisión arbitraria sería construir cotas por ambos lados y demostrar que la anchura tiende a cero con un control explícito. Incluso en ese caso, una identificación posterior sería necesaria para afirmar una fórmula cerrada. Las raíces de polinomios calculadas en redes finitas pueden orientar la búsqueda; las desigualdades demostradas son las que se pueden trasladar a una afirmación sobre \(p_c\).
