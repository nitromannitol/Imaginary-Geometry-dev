import IGBlueprint.Lib.N28_2FinRule

/-!
# Node 28.2: transport of the frozen local rule, second part

`localRule_transport`: `LocalRule` depends only on the two passages near the two visits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin

variable {a b c d : Passage} {k s u t v x D : ℝ} {e : Side}

section
variable (h : Twin a b s u) (h' : Twin c d t v)
include h h'

theorem paired_tr (hp : a.pairedAt c s t) : b.pairedAt d u v :=
  ⟨h.pb.arc u h.hb, h'.pb.arc v h'.hb, by rw [h.pos, h'.pos]; exact hp.2.2⟩

theorem out_tr (hp : a.matchedOut c k s t) : b.matchedOut d k u v :=
  (matchedOut_iff h.pb h'.pb h.hb h'.hb).2
    ((h.symm.outT.trans ((matchedOut_iff h.pa h'.pa h.ha h'.ha).1 hp)).trans h'.outT)

theorem in_tr (hp : a.matchedIn c k s t) : b.matchedIn d k u v :=
  (matchedIn_iff h.pb h'.pb h.hb h'.hb).2
    ((h.symm.inT.trans ((matchedIn_iff h.pa h'.pa h.ha h'.ha).1 hp)).trans h'.inT)

theorem sameIn_tr (hp : a.sameIn c s t) : b.sameIn d u v :=
  (sameIn_iff h.pb h'.pb h.hb h'.hb).2
    ((h.symm.co_neg.trans ((sameIn_iff h.pa h'.pa h.ha h'.ha).1 hp)).trans h'.co_neg)

theorem against_tr (hp : ∃ p ∈ a.I, ∃ q ∈ c.I, s < p ∧ q < t ∧ a.piece s p = c.piece t q) :
    ∃ p ∈ b.I, ∃ q ∈ d.I, u < p ∧ q < v ∧ b.piece u p = d.piece v q :=
  (against_iff h.pb h'.pb h.hb h'.hb).2
    ((h.symm.co.trans ((against_iff h.pa h'.pa h.ha h'.ha).1 hp)).trans h'.co_neg)

theorem raises_tr (hp : a.raises c k D) : b.raises d k D := by
  obtain ⟨j, hj⟩ := hp
  exact ⟨j, by rw [← h.fwd.1, ← h'.fwd.1]; exact hj⟩

theorem crosses_tr (hp : a.crossesAt c s t e) : b.crossesAt d u v e := by
  obtain ⟨h1, f, h2, h3, h4⟩ := hp
  refine ⟨paired_tr h h' h1, f, h.straight h2, fun h5 => h3 ?_, fun h5 => h4 ?_⟩
  · exact (h'.ev_left fun z _ => ¬ 0 < -e.sign * (f.F z).im).2 h5
  · exact (h'.ev_right fun z _ => ¬ 0 < -e.opp.sign * (f.F z).im).2 h5

theorem onSide_tr (hp : a.onSide c s t e) : b.onSide d u v e := by
  obtain ⟨h1, f, h2, h3⟩ := hp
  exact ⟨paired_tr h h' h1, f, h.straight h2, (h'.ev_near fun z => 0 ≤ -e.sign * (f.F z).im).1 h3⟩

theorem signed_tr (hp : a.signed c k s t e D) : b.signed d k u v e D := by
  obtain ⟨h1, f, h2, ⟨h3, h4⟩, m, n, ⟨h5, h6⟩, h7⟩ := hp
  refine ⟨paired_tr h h' h1, f, h.straight h2, ⟨?_, fun h8 => h4 ?_⟩, m, n, ⟨?_, ?_⟩, ?_⟩
  · exact (h'.ev_left fun z _ => 0 ≤ -e.sign * (f.F z).im).1 h3
  · exact (h'.ev_left fun z _ => ¬ 0 < -e.sign * (f.F z).im).2 h8
  · have := (h.ev_right fun z r => r + f.L (a.pos s) z = fullTurn * m).1 h5
    rw [← h.pos] at this
    exact this
  · have := (h'.ev_left fun z r => r + f.L z (c.pos t) =
      Flattening.halfArg e (-f.F z) + fullTurn * n).1 h6
    rw [← h'.pos] at this
    exact this
  · rw [← h.fwd.1, ← h'.fwd.1]; exact h7

theorem noCommon_tr (hp : a.noCommonNear c s t) : b.noCommonNear d u v := by
  obtain ⟨N, hN, V, hV, h1⟩ := hp
  have hN' : N ∩ a.I ∈ 𝓝 s := inter_mem hN (nhds_I (h.pa.arc s h.ha))
  have hV' : V ∩ c.I ∈ 𝓝 t := inter_mem hV (nhds_I (h'.pa.arc t h'.ha))
  have h2 := (Twin.co_near h.back hN').and (nhds_I (h.pb.arc u h.hb))
  have h3 := (Twin.co_near h'.back hV').and (nhds_I (h'.pb.arc v h'.hb))
  refine ⟨_, h2, _, h3, ?_⟩
  rintro p ⟨⟨p', hp', hpc⟩, hpI⟩ q ⟨⟨q', hq', hqc⟩, hqI⟩ h4
  exact h1 p' hp'.1 q' hq'.1 ((sameOut_iff h.pa h'.pa hp'.2 hq'.2).2
    ((hpc.symm.trans ((sameOut_iff h.pb h'.pb hpI hqI).1 h4)).trans hqc))

theorem rule_tr (hp : a.rule c k s t) : b.rule d k u v := by
  obtain ⟨⟨e, D, h1⟩, h2, h3⟩ := hp
  refine ⟨⟨e, D, signed_tr h h' h1⟩, fun e D h4 => ?_, fun e h4 => ?_⟩
  · obtain ⟨h5, h6, h7, h8, h9⟩ := h2 e D (signed_tr h.symm h'.symm h4)
    refine ⟨h5, raises_tr h h' h6, h7.trans ⟨crosses_tr h h', crosses_tr h.symm h'.symm⟩,
      h8.trans ⟨out_tr h h', out_tr h.symm h'.symm⟩, h9.trans ⟨fun h10 => ?_, fun h10 => ?_⟩⟩
    · exact ⟨onSide_tr h h' h10.1, noCommon_tr h h' h10.2⟩
    · exact ⟨onSide_tr h.symm h'.symm h10.1, noCommon_tr h.symm h'.symm h10.2⟩
  · obtain ⟨D, h5, h6⟩ := h3 e (crosses_tr h.symm h'.symm h4)
    exact ⟨D, signed_tr h h' h5, h6⟩

theorem realized_tr {T : GatePair → Set HField} {O : Window} {f : Fld O}
    (hp : RealizedPair k T f a c s t) : RealizedPair k T f b d u v := by
  obtain ⟨g, H', C, h1, h2, h3, h4, ⟨x, h5⟩, y, h6⟩ := hp
  exact ⟨g, H', C, h1, h2, h3, h4, ⟨x, h.carries h5⟩, y, h'.carries h6⟩

/-- **The local rule is a property of the two visits.** -/
theorem localRule_tr {T : GatePair → Set HField} {O O' : Window} {f : Fld O} {g : Fld O'}
    (hg : ∀ C : GateChart, C.good O → C.good O' ∧
      coordField C.cap C.map C.arg (chi k) g = coordField C.cap C.map C.arg (chi k) f)
    (hp : LocalRule k T f a c s t) : LocalRule k T g b d u v := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨fun h5 => ?_, fun h5 => ?_, fun h5 => ?_, fun h5 => h4 (against_tr h.symm h'.symm h5)⟩
  · obtain ⟨h6, h7⟩ := h1 (sameIn_tr h.symm h'.symm h5)
    exact ⟨in_tr h h' h6, out_tr h h' h7⟩
  · obtain ⟨h6, h7⟩ := h2 fun h8 => h5 (sameIn_tr h h' h8)
    refine ⟨?_, rule_tr h h' h7⟩
    obtain ⟨g', H', C, e1, e2, e3, e4, e5⟩ := realized_tr h h' h6
    exact ⟨g', H', C, e1, e2, (hg C e3).1, (hg C e3).2.trans e4, e5⟩
  · rcases h3 (raises_tr h.symm h'.symm h5) with h6 | ⟨e, h6⟩
    · exact .inl (out_tr h h' h6)
    · exact .inr ⟨e, onSide_tr h h' h6⟩

end

end IGBlueprint.Lib.N28_2Fin
