import IGBlueprint.Lib.N11_4SscSpb
import IGBlueprint.Lib.N11_4SsnFin
import IGBlueprint.Lib.N11_4Ssr
import IGBlueprint.Lib.N11_4SsaPos
import IGBlueprint.Lib.N11_4SsaRec

/-! # Node 11.4, `RestStep`: the later points of the path lie on the goal side

Let `σ` be the first stroke and `σ'` the last one, from the state `w`. On the clock of the whole path `σ` ends at the time `p₂` and `σ'` at `q₂`; `p₂ ≤ q₂`, since `σ'` ends at a point
where a stroke stops (`end_le`). A point `y` which comes after `σ` lies
* on the way along the flank after `σ'`; if `σ` and `σ'` end together it is a point of the flank after the end of `σ` (`Onward`);
* or it is joined to the end of `σ'` by the path itself, off the path up to `p₂`; and the domain after `σ'` (`AfterStep`) joins this point to the goal.
Nothing on the boxes is used. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Ssn
open IGBlueprint.Lib.N11_3Fin (I0 I1)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z w : Pt} {σ σ' m : Curve}

/-- The path so far and the stroke on the clock of the whole path. -/
theorem clock (h : Ready Φ N₀ B₀ z) (hP : Posed Φ univ z) (hi : z.μ ≠ .idle) (hs : Stroke Φ z σ) (hp : (z.m.join σ).Prefix m) (hM : (way z.u m).Simple) :
    ∃ q₁ q₂ : ℝ, 0 ≤ q₁ ∧ q₁ < q₂ ∧ q₂ ≤ 1 ∧ (way z.u m).run q₁ = σ.start ∧ (way z.u m).run q₂ = σ.finish ∧ σ.trace = (way z.u m).run '' Icc q₁ q₂ ∧
      z.P.trace ⊆ (way z.u m).run '' Icc 0 q₁ ∧ z.P.trace ∪ σ.trace = (way z.u m).run '' Icc 0 q₂ := by
  obtain ⟨q₁, q₂, a0, a1, a2, -, a4, a5, a6⟩ := piece h hP hi hs hp
  obtain ⟨-, t, ht, e⟩ := way_pre h hi hs hp
  have ej : z.P.finish = σ.start := by rw [hs.start, hP.tip]
  have cr := N11_3Fin.run_cont (way z.u m)
  have ends := N11_3Fin.seg_ends cr I0 ht
  have tr := N11_3Fin.seg_trace cr I0 ht
  rw [← N11_4Ssn.part_run, e] at ends tr
  rw [uIcc_of_le ht.1, N7_3Fin.trace_join ej] at tr
  have et : t = q₂ := hM ht ⟨a0.trans a1.le, a2⟩ (by rw [← ends.2, N8_4Fin.finish_join' ej, a5])
  rw [et] at tr
  refine ⟨q₁, q₂, a0, a1, a2, a4, a5, a6, fun q hq => ?_, tr⟩
  obtain ⟨s, hs', rfl⟩ := tr.subset (Or.inl hq)
  rcases le_total s q₁ with k | k
  · exact ⟨s, ⟨hs'.1, k⟩, rfl⟩
  · have h1 : (way z.u m).run s ∈ σ.trace := a6 ▸ ⟨s, ⟨k, hs'.2⟩, rfl⟩
    have h2 : (way z.u m).run s = σ.start := hs.meet ⟨h1, hq⟩
    exact ⟨q₁, ⟨a0, le_rfl⟩, a4.trans h2.symm⟩

theorem ends_mem (c : Curve) : c.start ∈ c.trace ∧ c.finish ∈ c.trace := ⟨N7_3Fin.start_mem _, N7_3Fin.finish_mem _⟩

theorem outward_tr (a : End) (c : Curve) : (a.outward c).trace = c.trace := by
  cases a
  · rfl
  · exact rev_tr c

/-- A closed set which contains the open trace contains the trace. -/
theorem tr_cl {c : Curve} {W : Set Sph} (hW : IsClosed W) (h : c.openTrace ⊆ W) : c.trace ⊆ W := by
  have e : unitInterval = closure (Ioo (0 : ℝ) 1) := (closure_Ioo zero_ne_one).symm
  rw [Curve.trace, e]
  exact ((N11_3Fin.run_cont c).mono e.symm.subset).image_closure.trans (closure_minimal h hW)

/-- The last state: either the arc ends with the stroke, or the walk goes on along the flank. -/
theorem last_cases (h : Ready Φ N₀ B₀ w) (hs : Stroke Φ w σ) (hi : w.μ ≠ .idle) (hF : Follow Φ w σ m) :
    (w.m.join σ).Prefix m ∧ (way w.u m = w.P.join σ ∨ ∃ f : Curve, f.start = σ.finish ∧ f.trace ⊆ wal Φ w.y ∧ Onward Φ w.y f ∧ σ.finish ∉ Φ.V Φ.b ∧
      (way w.u m).trace = (w.P.trace ∪ σ.trace) ∪ f.trace) := by
  rcases hF with ⟨-, rfl⟩ | ⟨f, f1, ⟨f2, f3⟩, f4, rfl⟩
  · exact ⟨prefix_refl _, Or.inl (way_pre h hi hs (prefix_refl _)).1⟩
  · have e1 : w.m.finish = σ.start := join_ok h hi hs
    have e2 : (w.m.join σ).finish = f.start := (N8_4Fin.finish_join' e1).trans f1.symm
    have hp : (w.m.join σ).Prefix ((w.m.join σ).join f) := N10_9Fin.prefix_join e2
    refine ⟨hp, Or.inr ⟨f, f1, f2, f3, f4, ?_⟩⟩
    have e3 : w.P.finish = σ.start := by rw [hs.start, (linked h hi).path]; exact (way_finish h).trans (linked h hi).last
    have e4 : (w.u.2.join w.u.1).finish = (w.m.join σ).start := (way_links h).2.trans (prefix_start (N10_9Fin.prefix_join e1))
    have e5 : way w.u ((w.m.join σ).join f) = (w.P.join σ).join f := by
      rw [← (way_pre h hi hs (prefix_refl _)).1]
      exact (N8_2Arc.tail_join_assoc e4 e2).symm
    rw [e5, N7_3Fin.trace_join ((N8_4Fin.finish_join' e3).trans f1.symm), N7_3Fin.trace_join e3]

/-- An arc ends at its first point in the gate of the other end. -/
theorem arc_end {c : Curve} {V : Set Sph} (hs : (c.through V).Simple) {q : Sph} (hq : q ∈ (c.through V).trace) (hV : q ∈ V) : q = (c.through V).finish := by
  have ht := first_mem c V
  have tr := N11_3Fin.seg_trace (N11_3Fin.run_cont c) I0 ht
  have en := N11_3Fin.seg_ends (N11_3Fin.run_cont c) I0 ht
  rw [← N11_4Ssn.part_run, uIcc_of_le ht.1] at tr
  rw [← N11_4Ssn.part_run] at en
  have hq' : q ∈ c.run '' Icc 0 (c.firstTime V) := tr ▸ hq
  obtain ⟨s, h1, rfl⟩ := hq'
  have h2 : c.firstTime V ≤ s := csInf_le ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩ (Or.inr ⟨⟨h1.1, h1.2.trans ht.2⟩, hV⟩)
  rw [le_antisymm h1.2 h2]
  exact en.2.symm

/-- **The later points of the path**: the proof for one walk. -/
theorem rest_one (hA : AfterStep) (h : Ready Φ N₀ B₀ z) (hP : Posed Φ univ z) (hw : Ready Φ N₀ B₀ w) (hPw : Posed Φ univ w) (f : z.μ = .fresh) (hi : w.μ ≠ .idle)
    (o : Over Φ z.y z.u m) (ex : w.x = z.x) (ey : w.y = z.y) (eu : w.u = z.u) (hs : Stroke Φ z σ) (hp : (z.m.join σ).Prefix m) (hs' : Stroke Φ w σ') (hF : Follow Φ w σ' m)
    {y : Sph} (hy : y ∈ (way z.u m).trace) (hn : y ∉ z.P.trace ∪ σ.trace) :
    σ.finish ∉ Φ.V Φ.b ∧ ∀ φ V, N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V → z.d.region ⊆ V →
      ∃ S : Set Sph, IsPreconnected S ∧ y ∈ S ∧ S ⊆ closure V ∧ Disjoint S (z.P.trace ∪ σ.trace) ∧ Far Φ z σ S := by
  have hz : z.μ ≠ .idle := by simp [f]
  set M := way z.u m with hMd
  have hM : M.Simple := o.1
  obtain ⟨hp', hl⟩ := last_cases hw hs' hi hF
  obtain ⟨p₁, p₂, a0, a1, a2, a3, a4, a5, a6, a7⟩ := clock h hP hz hs hp hM
  obtain ⟨q₁, q₂, b0, b1, b2, b3, b4, b5, b6, b7⟩ := clock hw hPw hi hs' hp' (by rw [eu]; exact hM)
  rw [eu] at b3 b4 b5 b6 b7 hl
  rw [← hMd] at b3 b4 b5 b6 b7 hl
  have ip : p₂ ∈ unitInterval := ⟨a0.trans a1.le, a2⟩
  have iq : q₂ ∈ unitInterval := ⟨b0.trans b1.le, b2⟩
  obtain ⟨s, hsI, rfl⟩ := hy
  have hsp : p₂ < s := not_le.1 fun k => hn (a7 ▸ ⟨s, ⟨hsI.1, k⟩, rfl⟩)
  -- the first stroke does not end after the last one
  have hle : p₂ ≤ q₂ := by
    by_contra hlt
    rw [not_le] at hlt
    rcases hl with hl | ⟨g, -, -, -, g4, -⟩
    · have e3 : w.P.finish = σ'.start := by rw [hs'.start, hPw.tip]
      have : M.run s ∈ M.run '' Icc 0 q₂ := by rw [← b7, ← N7_3Fin.trace_join e3, ← hl]; exact ⟨s, hsI, rfl⟩
      obtain ⟨r, hr, e⟩ := this
      have := hM ⟨hr.1, hr.2.trans b2⟩ hsI e
      linarith [hr.2]
    · rcases le_or_gt q₂ p₁ with k | k
      · -- the launch point of `z` comes before `σ'`
        have k1 : σ.start ∈ w.P.trace := by
          rw [hs.start, (h.fresh f).2.2, ← eu, ← hw.link, (linked hw hi).path]
          have e : (w.u.2.join w.u.1).finish = w.m.start := (way_links hw).2
          rw [show way w.u w.m = (w.u.2.join w.u.1).join w.m from rfl, N7_3Fin.trace_join e]
          exact Or.inr (ends_mem _).1
        obtain ⟨r, hr, e⟩ := b6 k1
        have := hM ⟨hr.1, hr.2.trans (b1.le.trans b2)⟩ ⟨a0, a1.le.trans a2⟩ (e.trans a3.symm)
        linarith [hr.2]
      · obtain ⟨d1, d2, -, -⟩ := hs'.stop.resolve_left fun k => g4 k.2.1
        have k1 : σ'.finish ∈ σ.trace := a5 ▸ ⟨q₂, ⟨k.le, hlt.le⟩, b4⟩
        have k2 : σ'.finish ∉ ({σ.start} : Set Sph) := fun e => by
          have := hM iq ⟨a0, a1.le.trans a2⟩ (b4.trans (Eq.trans e a3.symm))
          linarith
        rw [ey] at d1 d2
        have k3 : σ'.finish = σ.finish := hs.first ⟨k1, Or.inr ⟨d1, d2, k2⟩⟩
        have := hM iq ip (b4.trans (k3.trans a4.symm))
        linarith
  have cr := N11_3Fin.run_cont M
  have em : m.start = z.u.1.finish := start_eq h hp hs hz
  have eM : (z.u.2.join z.u.1).finish = m.start := by rw [(way_links h).2, h.link, em]
  refine ⟨fun hV => ?_, fun φ V L hzV => ?_⟩
  · -- a stroke which comes to the gate is the end of the arc
    have k1 : σ.finish ∈ m.trace := prefix_sub hp (by
      rw [N7_3Fin.trace_join (join_ok h hz hs)]; exact Or.inr (ends_mem _).2)
    have k2 : m = ((way z.u m).after (Φ.path (way z.u m))).through (Φ.V Φ.b) := o.2.2.2.symm
    have k3 : m.Simple := o.2.2.2 ▸ o.2.1.simple
    have k4 : σ.finish = m.finish := by
      rw [k2] at k1 k3 ⊢
      exact arc_end k3 k1 hV
    have k5 : M.finish = m.finish := N8_4Fin.finish_join' eM
    have := hM ip I1 (a4.trans (k4.trans k5.symm))
    linarith [hsI.2]
  -- the domain after the last stroke
  obtain ⟨g, -, hg, eP, hgs⟩ := hA A Φ w σ' hPw (linked hw hi) hs'
  have Lz : N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V := L
  obtain ⟨φ', V', L', hwV, hwd⟩ := hw.lane
  rw [ex, ey] at L'
  have wV : wal Φ z.y ⊆ closure V' := by rw [wal_eq z.x]; exact wall_cl L'
  have pV : w.P.trace ∪ σ'.trace ⊆ closure V' := by
    refine union_subset (by rw [(linked hw hi).path]; exact hwV) (tr_cl isClosed_closure (hs'.inside.trans (union_subset (hwd.trans subset_closure) ?_)))
    rw [ey]; exact wV
  have VV : V = V' := by
    obtain ⟨p, k1, k2⟩ := stroke_in h.good.2.1 hs
    have k3 : p ∈ closure V' := pV (b7 ▸ image_mono (Icc_subset_Icc_right hle) (a7 ▸ Or.inr k1))
    obtain ⟨p', k4, k5⟩ := mem_closure_iff.1 k3 V L.chart.1.2.1.1 (hzV k2)
    exact lane_eq L L' ⟨p', k4, k5⟩
  rw [← VV] at wV pV hwd
  have eT : (tot w σ' g).P.trace = M.run '' Icc 0 q₂ := by
    rw [eP, N7_3Fin.trace_join (by rw [hs'.start, hPw.tip]), b7]
  -- the path between two times after `p₂`, with the domain after the last stroke
  have key : ∀ t₁ t₂ : ℝ, p₂ < t₁ → t₂ ≤ 1 → (∀ t ∈ Icc t₁ t₂, M.run t ∈ closure V) → s ∈ Icc t₁ t₂ → q₂ ∈ Icc t₁ t₂ →
      ∃ S : Set Sph, IsPreconnected S ∧ M.run s ∈ S ∧ S ⊆ closure V ∧ Disjoint S (z.P.trace ∪ σ.trace) ∧ Far Φ z σ S := by
    intro t₁ t₂ h1 h2 h3 hs1 hq1
    have sub : Icc t₁ t₂ ⊆ unitInterval := Icc_subset_Icc (ip.1.trans h1.le) h2
    have gc : IsPreconnected g.region := comp_conn hg.region
    have fc := hg.chart.2
    have gcl : ∀ u ∈ closure half, g.f u ∈ closure g.region := fun u hu =>
      ((fc u hu).mono subset_closure).mem_closure_image hu
    have e2 : M.run q₂ ∈ closure g.region := by
      have k1 : g.f (pt 0) = M.run q₂ := by
        have := hg.tip
        rw [eP, N8_4Fin.finish_join' (by rw [hs'.start, hPw.tip])] at this
        exact this.trans b4.symm
      rw [← k1]
      exact gcl _ (N11_4Ssr.zero_real' ▸ N14_1FinTrcFwd.real_closed 0)
    have gc' : IsPreconnected (insert (M.run q₂) g.region) := gc.subset_closure (subset_insert _ _) (insert_subset e2 subset_closure)
    refine ⟨M.run '' Icc t₁ t₂ ∪ insert (M.run q₂) g.region, IsPreconnected.union (M.run q₂) ⟨q₂, hq1, rfl⟩ (mem_insert _ _)
      (isPreconnected_Icc.image _ (cr.mono sub)) gc', Or.inl ⟨s, hs1, rfl⟩, ?_, ?_, Or.inl ?_⟩
    · refine union_subset (by rintro _ ⟨t, ht, rfl⟩; exact h3 t ht) (insert_subset (h3 _ hq1) ?_)
      exact (hgs.trans hwd).trans subset_closure
    · rw [disjoint_left, a7]
      have o1 : ∀ t ∈ Icc t₁ t₂, M.run t ∉ M.run '' Icc 0 p₂ := by
        rintro t ht ⟨r, hr, e⟩
        have := hM ⟨hr.1, hr.2.trans a2⟩ (sub ht) e
        linarith [hr.2, ht.1]
      rintro q (⟨t, ht, rfl⟩ | rfl | hq)
      · exact o1 t ht
      · exact o1 _ hq1
      · refine fun k => (hg.off_cut hq).2 (Or.inr ?_)
        rw [eT]
        exact image_mono (Icc_subset_Icc_right hle) k
    · have k1 : g.f pole = Φ.a.turn pole := by rw [N11_4Ssn.ends_turn]; exact hg.goal
      rw [← k1]
      exact closure_mono (subset_union_of_subset_right (subset_insert _ _) _) (gcl _ N4_5.pole_mem_closure_half)
  have inV : ∀ t ∈ Icc 0 q₂, M.run t ∈ closure V := fun t ht => pV (b7 ▸ mem_image_of_mem _ ht)
  rcases le_or_gt s q₂ with k | k
  · exact key s q₂ hsp b2 (fun t ht => inV t ⟨hsI.1.trans ht.1, ht.2⟩) ⟨le_rfl, k⟩ ⟨k, le_rfl⟩
  -- the point lies on the way along the flank
  have off : M.run s ∉ w.P.trace ∪ σ'.trace := by
    rw [b7]
    rintro ⟨r, hr, e⟩
    have := hM ⟨hr.1, hr.2.trans b2⟩ hsI e
    linarith [hr.2]
  obtain ⟨g', g1, g2, g3, -, g5⟩ : ∃ f : Curve, f.start = σ'.finish ∧ f.trace ⊆ wal Φ w.y ∧ Onward Φ w.y f ∧ σ'.finish ∉ Φ.V Φ.b ∧
      M.trace = (w.P.trace ∪ σ'.trace) ∪ f.trace := by
    refine hl.resolve_left fun e => off ?_
    rw [← N7_3Fin.trace_join (by rw [hs'.start, hPw.tip]), ← e]
    exact ⟨s, hsI, rfl⟩
  rw [ey] at g2 g3
  have allV : ∀ t ∈ unitInterval, M.run t ∈ closure V := fun t ht => by
    rcases g5.subset ⟨t, ht, rfl⟩ with k | k
    · exact pV k
    · exact wV (g2 k)
  rcases hle.lt_or_eq with hlt | heq
  · exact key q₂ s hlt hsI.2 (fun t ht => allV t ⟨iq.1.trans ht.1, ht.2.trans hsI.2⟩) ⟨k.le, le_rfl⟩ ⟨le_rfl, k.le⟩
  -- the two strokes end together
  have mg : M.run s ∈ g'.trace := (g5.subset ⟨s, hsI, rfl⟩).resolve_left off
  have ee : σ.finish = σ'.finish := by rw [← a4, ← b4, heq]
  have on : ∀ q ∈ wal Φ z.y, ∃ t ∈ unitInterval, (Φ.a.outward (flk Φ z.x z.y Φ.s)).run t = q := fun q hq => by
    rw [wal_eq z.x, ← outward_tr Φ.a] at hq
    exact hq
  obtain ⟨t₀, i0, e0⟩ := on σ.finish (by rw [ee, ← g1]; exact g2 (ends_mem _).1)
  obtain ⟨t₁, i1, e1⟩ := on (M.run s) (g2 mg)
  have fe : flk Φ default z.y Φ.s = flk Φ z.x z.y Φ.s := by simp [flk]
  have le : t₀ ≤ t₁ := g3 t₀ i0 t₁ i1 (by rw [fe, e0, ee, g1]) (by rw [fe, e1]; exact mg)
  refine ⟨{M.run s}, isPreconnected_singleton, rfl, singleton_subset_iff.2 (allV s hsI), disjoint_singleton_left.2 hn, Or.inr ⟨t₀, i0, t₁, i1, e0, lt_of_le_of_ne le ?_, e1⟩⟩
  rintro rfl
  have := hM ip hsI (a4.trans (e0.symm.trans e1))
  linarith

/-- **`RestStep`** for schemes whose ready states are posed. -/
theorem restStep_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hA : AfterStep) (hP : PoseStep Adm i k p) : RestStep Adm i k p := by
  filter_upwards [hP] with L hL A hAd J₀ J₁ h₀ h₁ s N₀ B₀
  obtain ⟨Dm, q⟩ := hL A hAd J₀ J₁ h₀ h₁ s
  refine ⟨Dm, fun C D D₀ D₁ => ?_⟩
  intro Φ hΦ z m h o en f σ hs hp y hy hn
  have po : ∀ v, Ready Φ N₀ B₀ v → v.μ ≠ .idle → Posed Φ univ v := fun v hv hi => by
    have := q C D D₀ D₁ hΦ N₀ B₀ v hv
    rwa [zone_univ hi] at this
  obtain ⟨w, σ', hw, ex, ey, eu, hl⟩ := en
  rcases hl with ⟨hs', hi, hF⟩ | ⟨hi, -, -⟩
  · exact rest_one hA h (po z h (by simp [f])) hw (po w hw hi) f hi o ex ey eu hs hp hs' hF hy hn
  · exact absurd (h.fresh f).1 (hw.idle hi).1

/-- **`RestStep` for the schemes of the theorem.** -/
theorem restStep_used (hA : AfterStep) (i : Bool) (k : ℝ) (p : Profile) : RestStep N11_4Gek.AdmUsedK i k p := restStep_of hA (N11_4Ssa.poseStep i k p)

/-- **What is seen from the gates**, from `AfterStep` alone. -/
theorem seenPart_after (hA : AfterStep) (i : Bool) (k : ℝ) (p : Profile) : SeenPart N11_4Gek.AdmUsedK i k p :=
  seenPart_ofW (N11_4Ssa.poseStep i k p) hA N11_4Ssr.rimStep (N11_4Ssa.recStep i k p) (pocketStepW_rest_used (restStep_used hA i k p))

end IGBlueprint.Lib.N11_4Srj
