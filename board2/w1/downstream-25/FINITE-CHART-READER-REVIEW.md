07:55Z — Request exact helper factor review, two existing N29_2 files,
for the chart-free Borel terminal-angle read (25.6). Board proposals
finite-chart-reader-proposal/N29_2ExteriorReadCore.lean and
N29_2ExteriorCorrection.lean. Same imports and original public headers.
The existing chart reader uses generated only for GoodRay and actual
reciprocalDisk at the fixed cut; retain those exact two hypotheses in
exists_measurable_recip_from_compact_trace. Likewise existing normalized
Q/L correction proof uses only those two facts. Expose
exists_measurable_exteriorCorrection_from_compact_trace, preserve old
generated theorem by passing its existing facts to the new core.
This works on finite proper compact records, including actual absolute
mark lifts, without assuming a globally generated extension. Then use
existing strict N25_5BankChartInverse for the joint inverse read and
recorded compact codes for the scalar correction. No live edit while
current ticket is admitted.
5d6d485dec47868429dd06448363ee9b32cb8aa27f67a46ac1438b9f0aa40579  ../../board2/w1/downstream-25/finite-chart-reader-proposal/N29_2ExteriorCorrection.lean
6683d5d14065446af6b9209492c03cb1d109543d3394ceec54c5e9929cddb013  ../../board2/w1/downstream-25/finite-chart-reader-proposal/N29_2ExteriorReadCore.lean
