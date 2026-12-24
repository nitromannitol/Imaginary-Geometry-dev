# WpFirst: notes of igx-w2 for group L (2026-12-23)
Statement: `IGBlueprint.Root811.WpFirst` (own.lean; also in FirstEndExists.2302458dd707.lean).
Idea: the rate of the winding as R -> 0 equals the forward rate 2*q*mu/(rho+2) of N76_9Fin.ae_rate (that one is only R -> oo).
With mu = -c/sqrt q and rho+2 = r*sqrt q/pi this is germ value c (algebra checked in `ae_germ_start`, hypothesis `hγ`).
Attempt: Germ.wp-attempt.lean (Germ.lean plus one section), three theorems:
1. `center_backward`: (reciprocalCenter(-t) - reciprocalCenter(0))/t -> 2 q mu/(rho+2). The increment read backward from
   `driftStep` at s = -n is pre-Brownian (Gaussian + covariance), so BMLLN.ae_tendsto_div_atTop applies; no Borel-Cantelli.
2. `ae_inner_rate`: theta(firstRadius R)/log R at 0+, from 1 and N75_0Fin.corrected (its bounds hold for every R > 0).
3. `ae_germ_start`: exactly the body of WpFirst: germ of e.prefixTo 0, clock change by Germ.pre_run, timeStep for first radii.
State at the one compile: the only errors are inside 1 (in `hrev` the closing algebra; then the binder named I, which is
the unit interval notation here: rename it). 2 and 3 raised no error; 3 shows sorryAx only through 1.
