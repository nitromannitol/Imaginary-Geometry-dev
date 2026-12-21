# 6.3 fallback variants for N6_3MeetEvent.measurableSet_merge_time (2026-12-21T11:33:24Z)

Board-only. They are not in the tree: ticket b-1221-0551's sources are immutable while it waits.
Use them only if ProbeMeetEvent / ActualGroup in b-1221-0551 show measurableSet_merge_time failing again (the earlier b-1221-0457 failure was a whnf heartbeat timeout at line 53).
Pick the variant whose probe steps (p1..p10) passed. Each keeps the exact statement; only the proof changes.

- **Variant A** (no separate set equality; preimage closed by exact):
  hmap := N61_1.measurable_cmap (N5_2.continuous_translate _) (probe p2, avoiding Continuous.measurable on Curve);
  hpair as before;
  exact (measurableSet_lt N5_2.measurable_pair_firstTime measurable_const).preimage hpair.
- **Variant B** (pure measurableSet_lt on an explicitly typed measurable function):
  have hg : Measurable fun p : Curve × Curve => (p.2.map (translate (y : ℂ))).firstTime p.1.trace := N5_2.measurable_pair_firstTime.comp hpair;
  exact measurableSet_lt hg measurable_const.
- **Variant C:** A or B wrapped in set_option maxHeartbeats 400000 in, if the probe shows success only above the default budget.
