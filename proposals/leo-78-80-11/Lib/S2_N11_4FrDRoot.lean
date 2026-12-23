import IGBlueprint.Lib.S2_N11_4FrDHull
import IGBlueprint.Lib.S2_N11_4FreWin
import IGBlueprint.Lib.S2_N11_4Front
import IGBlueprint.Lib.N31_6

/-!
# Node 11.4, the alternative domain: `DomainStep`

The cut and the domain for a junction whose middle label some chord uses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4FrD

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N14_1FinTrcInn

/-- A curve which follows a tube starts in the first patch, and each of its points lies in a patch. -/
theorem follows_patch {T : Tube} (hT : T.valid) {d : Curve} (h : T.follows d) :
    d.start ∈ T.patch 0 ∧ ∀ q ∈ d.trace, ∃ i < T.n, q ∈ T.patch i := by
  obtain ⟨a, ⟨a0, a1, am⟩, hp⟩ := h
  have mono : ∀ j k, j ≤ k → k ≤ T.n → a j ≤ a k := by
    intro j k hjk
    induction hjk with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun hk => (ih (by omega)).trans (am _ (by omega))
  have h01 : ∀ j ≤ T.n, a j ∈ unitInterval := fun j hj =>
    ⟨a0 ▸ mono 0 j (Nat.zero_le j) hj, a1 ▸ mono j _ hj le_rfl⟩
  have hin : ∀ i < T.n, ∀ t ∈ Icc (a i) (a (i + 1)), d.run t ∈ T.patch i := fun i hi t ht => hp i hi (by
    rw [N15_1.trace_part d (h01 i hi.le).1 (am i hi) (h01 (i + 1) hi).2]
    exact mem_image_of_mem _ ht)
  refine ⟨hin 0 hT.1 0 ⟨a0.le, (h01 1 hT.1).1⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have : ∀ m, m ≤ T.n → t ≤ a m → 0 < m → ∃ i < m, t ∈ Icc (a i) (a (i + 1)) := by
    intro m
    induction m with
    | zero => intro _ _ h; exact absurd h (lt_irrefl 0)
    | succ m ih =>
      intro hm htm _
      rcases le_or_gt (a m) t with h | h
      · exact ⟨m, Nat.lt_succ_self m, h, htm⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact absurd ht.1 (not_le.2 (a0 ▸ h))
      obtain ⟨i, hi, hit⟩ := ih (by omega) h.le hm0
      exact ⟨i, hi.trans (Nat.lt_succ_self m), hit⟩
  obtain ⟨i, hi, hit⟩ := this _ le_rfl (a1.symm ▸ ht.2) hT.1
  exact ⟨i, hi, hin i hi t hit⟩

/-- **The followers stay off the cut**, with their limits. -/
theorem followers_off {B : EndBox} (hB : B.valid) {e : End} {L : ℝ} (hL : 0 < L) {T : Tube}
    (hT : Through T e L 8) (hstart : closure (T.patch 0) ⊆ B.F '' {z ∈ EndBox.frame | |z.im| ≤ 2})
    {c : Curve} (htube : OffTube e 0 T 1 c) (hstage : Disjoint c.trace (closure (e.near (5 * L))))
    {r₀ : ℝ} {K : Set Sph} (hK : IsCut B e (12 * L) c r₀ K) {E : Set Curve}
    (hE : ∀ d ∈ E, T.follows d ∧ d.trace ⊆ closure half ∧
      Disjoint d.trace (B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2})) :
    Disjoint (closure (⋃ d ∈ E, d.trace)) K := by
  have hTv := hT.ends.1
  have h1 : closure (⋃ d ∈ E, d.trace) ⊆ e.near (-(12 * L)) := by
    refine (closure_mono (iUnion₂_subset fun d hd q hq => ?_)).trans
      (closure_near e (show 4 * L < 12 * L by linarith))
    obtain ⟨i, hi, hqi⟩ := (follows_patch hTv (hE d hd).1).2 q hq
    exact hT.banks i hi ⟨hqi, (hE d hd).2.1 hq⟩
  -- off the open far part of the box
  set O : Set ℂ := {z : ℂ | (1 / 2 < z.re ∧ z.re < 5) ∧ |z.im| < 2} with hO
  have hOo : IsOpen O := ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)).inter (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
  have hOi : O ⊆ ins := fun w hw => ⟨⟨by linarith [hw.1.1], hw.1.2⟩,
    by linarith [(abs_lt.1 hw.2).1], by linarith [(abs_lt.1 hw.2).2]⟩
  have h2 : closure (⋃ d ∈ E, d.trace) ⊆ (B.F '' O)ᶜ := by
    refine closure_minimal (iUnion₂_subset fun d hd q hq hqO => ?_) (box_isOpen hB hOo hOi).isClosed_compl
    obtain ⟨w, hw, rfl⟩ := hqO
    exact disjoint_left.1 (hE d hd).2.2 hq ⟨w, ⟨ins_sub (hOi hw), hw.1.1.le, hw.2.le⟩, rfl⟩
  -- patch by patch
  set A₀ : Set ℂ := {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2} with hA₀
  have cA : IsClosed (B.F '' A₀) := (box_compact hB (N11_3Fin.frame_compact.isClosed.inter
    ((isClosed_le continuous_re continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const))) fun _ h => h.1).isClosed
  have h3 : closure (⋃ d ∈ E, d.trace) ⊆
      (B.F '' A₀ ∪ ⋃ i ∈ {i | 1 ≤ i ∧ i + 1 < T.n}, closure (T.patch i)) ∪ closure (e.near (5 * L)) := by
    have hfin : {i | 1 ≤ i ∧ i + 1 < T.n}.Finite := (finite_lt_nat T.n).subset fun i hi => by
      have := hi.2
      show i < T.n
      omega
    refine closure_minimal (iUnion₂_subset fun d hd q hq => ?_)
      ((cA.union (hfin.isClosed_biUnion fun i _ => isClosed_closure)).union isClosed_closure)
    obtain ⟨i, hi, hqi⟩ := (follows_patch hTv (hE d hd).1).2 q hq
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨z, hz, rfl⟩ := hstart (subset_closure hqi)
      refine Or.inl (Or.inl ⟨z, ⟨hz.1, ?_, hz.2⟩, rfl⟩)
      by_contra k
      exact disjoint_left.1 (hE d hd).2.2 hq ⟨z, ⟨hz.1, by linarith [not_le.1 k], hz.2⟩, rfl⟩
    · by_cases h : i + 1 < T.n
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, ⟨hi0, h⟩, subset_closure hqi⟩))
      · have : i = T.n - 1 := by omega
        subst this
        exact Or.inr (subset_closure (near_sub e (by linarith) (hT.ends.2.2.1 ⟨hqi, (hE d hd).2.1 hq⟩)))
  rw [disjoint_left]
  intro p hp hk
  rcases hK.kinds p hk with h | ⟨w, hw, rfl⟩ | ⟨hpc, hpn⟩
  · exact h (h1 hp)
  · exact h2 hp ⟨w, ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, by linarith [hw.2]⟩, rfl⟩
  · rcases h3 hp with (h | h) | h
    · exact hpn h
    · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 h
      have h4 := htube i hi.1 hi.2
      have e1 : patchAt e 0 T i = T.patch i := by
        unfold patchAt
        rw [mul_zero, Real.exp_zero]
        have : dilation 1 = id := by
          funext q
          induction q using OnePoint.rec with
          | infty => rfl
          | coe z => show OnePoint.some (((1 : ℝ) : ℂ) * z) = OnePoint.some z; rw [ofReal_one, one_mul]
        rw [this, image_id]
      rw [e1] at h4
      exact disjoint_left.1 h4 hpi hpc
    · exact disjoint_left.1 hstage hpc h

/-- An outward chord starts at the end. -/
theorem outward_start (e : End) {c : Curve} (hc : halfChord c) : (e.outward c).start = e.turn (pt 0) := by
  cases e
  · exact hc.1
  · show c.rev.start = exchange (pt 0)
    rw [N31_6.start_rev, hc.2.1]
    show pole = dilation (-1) (invert (pt 0))
    rw [show invert (pt 0) = pole from ite_eq_left rfl]
    rfl

/-- **P1: the alternative domain.** -/
theorem domainStep : DomainStep := by
  intro J hJ ⟨c, hc⟩
  have hL := hJ.pos
  have hbox := hJ.models.midBox J.i
  have hin := hJ.models.midInner J.i
  have hthr := (hJ.models.midThrough J.i).1
  have hval := hJ.valid.1 J.i
  obtain ⟨r₀, hr, hfl, hfg, hfr⟩ := hin.fixed
  have hBe : (J.mid J.i).box = (J.A.mid J.i).B := hbox.box
  have hOe : (J.mid J.i).outer = (J.A.mid J.i).broad := hbox.outer
  set F := J.mid J.i with hF
  set B := (J.A.mid J.i).B with hBd
  have hB : B.valid := hval.1
  have hstart := hin.start
  rw [hBe, hOe] at hstart
  have hBW : B.area ⊆ J.e.near (-(12 * J.L)) := fun p hp =>
    near_sub _ (by linarith) (Front.band_near J.e hL (hB.2.2 hp) (hval.2.1 hp))
  -- the central arc
  obtain ⟨t, ht, hmem, hfar, -⟩ := hJ.central.midArc J.i c hc
  obtain ⟨-, hcK⟩ := hJ.central.midCompact J.i
  obtain ⟨-, k2, k3, -, k5, k6⟩ := hcK _ hmem
  set b := centralPart (J.A.mid J.i) J.e c with hb
  set z := J.e.outward c with hz
  have hzC := N11_3Fin.run_cont z
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hB z
  have hσ : σ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  have hbs : b = N11_3Fin.seg z.run σ 1 := by
    show B.fromV z = _
    unfold EndBox.fromV; rw [k.toV]
    have h := N11_3Fin.seg_after hzC N11_3Fin.I0 N11_3Fin.I1 hσ
    rw [← N11_3Fin.seg_run z, show (0:ℝ)+(1-0)*σ = σ by ring] at h
    exact h
  have hpass : B.passes z := hc.2.2.1
  have hσv : z.run σ ∈ B.v := by
    have h := hpass.2.1.2.1
    rwa [k.cross, (N11_3Fin.seg_ends hzC hσ k.T_mem).1] at h
  have hv : (b.part 0 t).start ∈ B.v := by
    rw [N31_6.start_part]
    show b.start ∈ B.v
    rw [hbs, (N11_3Fin.seg_ends hzC hσ N11_3Fin.I1).1]
    exact hσv
  have hfin : (b.part 0 t).finish ∉ J.e.near (-(12 * J.L)) := by
    rw [N31_6.finish_part]
    exact fun h => hfar (near_sub _ (by linarith) h)
  obtain ⟨K, hK⟩ := exists_cut hB hr hBW k6 hv k2 hfin
  -- the followers
  set E : Set Curve := {d | (J.A.mid J.i).broad.follows d ∧ d.start ∈ B.v ∧ d.trace ⊆ closure half} with hEd
  have hE1 : ∀ d ∈ E, (J.A.mid J.i).broad.follows d ∧ d.trace ⊆ closure half ∧
      Disjoint d.trace (B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) := by
    rintro d ⟨h1, h2, h3⟩
    have h := (hbox.valid.2.2.2.2.2.2.2.2.2.2.2.2.1 d (hOe ▸ h1) (by rw [hBe]; exact h2)).2
    rw [hBe, N14_1.trace_rev_eq] at h
    exact ⟨h1, h3, h⟩
  have hoff := followers_off hB hL hthr hstart k3 k5.1 hK hE1
  have hE2 : ∀ d ∈ E, d.start ∈ B.F '' fore ∧ d.trace ⊆ closure half := by
    rintro d ⟨h1, ⟨w, hw, h2⟩, h3⟩
    refine ⟨?_, h3⟩
    obtain ⟨w', hw', h4⟩ := hstart (subset_closure (follows_patch hthr.ends.1 h1).1)
    have : w' = w := hB.2.1 hw'.1 hw.1 (h4.trans h2.symm)
    subst this
    exact ⟨w', ⟨⟨by rw [hw.2]; norm_num, by rw [hw.2]; norm_num⟩, hw'.2⟩, h4⟩
  set p₀ := J.e.turn (pt 0) with hp₀d
  have hp₀ : p₀ ∉ half := fun h => by
    obtain ⟨w, hw, e1⟩ := (turn_mem_half J.e _).1 h
    rw [OnePoint.coe_injective e1] at hw
    exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  have hd : ∃ d ∈ E, p₀ ∈ d.trace := by
    have h1 : (B.toV z).trace = z.run '' Icc 0 σ := by
      rw [k.toV, N11_3Fin.seg_trace hzC N11_3Fin.I0 hσ, uIcc_of_le hσ.1]
    refine ⟨(B.toV z).rev, ⟨hc.2.2.2.2, ?_, ?_⟩, ?_⟩
    · rw [N31_6.start_rev, k.toV, (N11_3Fin.seg_ends hzC N11_3Fin.I0 hσ).2]
      exact hσv
    · rw [N14_1.trace_rev_eq, h1]
      have h2 : z.trace = c.trace := by
        rw [hz]
        cases J.e
        · rfl
        · exact N14_1.trace_rev_eq c
      exact (image_mono (Icc_subset_Icc le_rfl hσ.2)).trans ((show z.trace ⊆ closure half by rw [h2]; exact hc.1.2.2))
    · rw [N14_1.trace_rev_eq, h1, hp₀d, ← outward_start J.e hc.1]
      exact mem_image_of_mem _ ⟨le_rfl, hσ.1⟩
  obtain ⟨U, hU, u1, u2, u3, u4⟩ := exists_domain hB hBW hr hK hE2 hoff hp₀ hd
  have hX : {z : ℂ | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1} ⊆ fore := fun w hw =>
    ⟨⟨by linarith [hw.1.1], hw.1.2⟩, by linarith [hw.2]⟩
  have hXc : IsClosed (B.F '' {z : ℂ | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1}) := (box_compact hB
    (((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const)).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const)) (hX.trans fore_sub)).isClosed
  have hEc : closure (⋃ d ∈ E, d.trace) ⊆ closure half :=
    closure_minimal (iUnion₂_subset fun d hd => hd.2.2) isClosed_closure
  obtain ⟨d₀, hd₀, hpd⟩ := hd
  have hEsub : ∀ d ∈ E, d.trace ⊆ closure (⋃ d ∈ E, d.trace) := fun d hdE =>
    (subset_biUnion_of_mem (u := fun d : Curve => d.trace) hdE).trans subset_closure
  refine ⟨r₀, K, U, closure (⋃ d ∈ E, d.trace) ∪ B.F '' {z : ℂ | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1}, ?_⟩
  exact {
    range := hr
    launch := hfl
    goal := hfg
    region := hfr
    closed := hK.closed
    conn := hK.conn
    loc := hK.loc
    far := hK.far
    low := hK.low
    block := by show F.box.F '' _ ⊆ K; rw [hBe]; exact hK.block
    comp := hU
    inner := by show F.box.F '' _ ⊆ U; rw [hBe]; exact u1
    shore := u3
    hull := (isClosed_closure.union hXc).isCompact
    hull_half := union_subset hEc (((image_mono (hX.trans fore_sub)).trans hB.2.2).trans subset_closure)
    hull_off := disjoint_union_left.2 ⟨hoff, (fore_off hB hBW hK).mono_left (image_mono hX)⟩
    hull_in := by
      rintro p ⟨h | h, hp⟩
      exacts [u4 ⟨h, hp⟩, u2 (image_mono hX h)]
    base := Or.inl (hEsub d₀ hd₀ hpd)
    crossing := by show F.box.F '' _ ⊆ _; rw [hBe]; exact subset_union_right
    outer := by
      intro d h1 h2 h3
      have h1' : (J.A.mid J.i).broad.follows d := hOe ▸ h1
      have h2' : d.start ∈ B.v := hBe ▸ h2
      exact (hEsub d ⟨h1', h2', h3⟩).trans subset_union_left }

end Lib.N11_4FrD
end IGBlueprint
