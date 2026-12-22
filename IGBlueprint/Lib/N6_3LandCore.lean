import IGBlueprint.Lib.N6_3PrefixTransfer
import IGBlueprint.Lib.N6_3LandMerge

/-!
# Node 6.3: a corridor landing of the local chord puts the pair in the merger event

IG.tex 2394-2407. In the excursion disk of the first line `c` over `y` (a right pocket `p` with
`p.chart (realPt 1) = realPt y`), the local chord `l` lands on an interval `J` of the opposite ray
whose chart image lies in the chosen subarc `c.run '' (q1, q2)`, and its earlier real contacts lie
in a neighbourhood `U` of the launch whose real points are sent off `I = [-M, y-e]`
(`ConfinedLanding`, from the corridor lemma 5.4). The ambient second line `C` (recentred at `y`)
agrees with `l` through the buffered records of node 5.2, so the precontact transfer
(`N6_3PrefixTransfer.prefix_transfer_trace_pre`) makes `C` reach the subarc with its earlier real
contacts off `I`. With the merger after a contact, `(c, C)` is in the merger event
(`N6_3LandMerge.mem_mergeEvent`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N6_3LandCore
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N6_3Interval

/-- Real points are not in the open half-plane. -/
theorem realPt_notMem_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, he⟩
  have e : z = (x : ℂ) := OnePoint.coe_injective he
  have h : (0 : ℝ) < z.im := hz
  rw [e, Complex.ofReal_im] at h
  exact lt_irrefl _ h

/-- Translating back. -/
theorem translate_translate_neg (a : ℂ) (z : Sph) : translate a (translate (-a) z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show ((z + -a + a : ℂ) : Sph) = (z : Sph)
    congr 1
    ring

/-- The launch point, translated to `y`. -/
theorem translate_pt_zero (y : ℝ) : translate (y : ℂ) (pt 0) = realPt y := by
  show OnePoint.map (fun z => z + (y : ℂ)) ((0 : ℂ) : Sph) = (((y : ℝ) : ℂ) : Sph)
  rw [OnePoint.map_some]
  congr 1
  simp

/-- **A corridor landing of the local chord puts the pair in the merger event.** -/
theorem land_merge {Fset : Set {N : Nest // N.valid}}
    (hF : ∀ N : {N : Nest // N.valid}, ∀ K V : Set (closure half), IsCompact K → IsOpen V →
      K ⊆ N5_2.innerRelative N.val → N5_2.outerRelative N.val ⊆ V →
      ∃ M ∈ Fset, K ⊆ N5_2.innerRelative M.val ∧ N5_2.outerRelative M.val ⊆ V)
    {p : Pocket} {c C l : Curve} (hp : p.ofChord c) (hs : p.side = .right)
    {y M e q1 q2 : ℝ} (h0 : p.chart (realPt 1) = realPt y) {w v : Word} (hw : w.ready)
    (hv : v.ready)
    (hC0 : C.start = pt 0) (hCh : C.trace ⊆ closure half) (hCs : C.Simple)
    (hl0 : l.start = pt 0) (hlh : l.trace ⊆ closure half) (hls : l.Simple)
    (hlpole : pole ∈ l.trace → l.finish = pole)
    (hrec : ∀ N ∈ Fset, MapsTo (translate (y : ℂ)) (closure (onSphere N.val.outer.inside))
        (onSphere p.dom ∪ p.base) →
      (⟨w, id, fun _ => 0⟩ : Launch).segment N.val C =
      (⟨v, embedAt (InverseOn p.chart (closure half)) y 1,
        fun z => -p.arg (localCoord (InverseOn p.chart (closure half)) (z + y))⟩ : Launch).segment
          N.val l)
    {J : Set ℝ} {U : Region} {d : Prop} (hland : ConfinedLanding l J univ U d)
    (hJ : ∀ j ∈ J, ∃ r ∈ Ioo q1 q2, p.chart (realPt (j + 1)) = c.run r)
    (h0U : pt 0 ∈ U)
    (hU : ∀ z ∈ U, z ∈ closure half → z ∉ half →
      translate ((1 : ℝ) : ℂ) z ∈ p.side.physicalRay ∧
        translate (y : ℂ) (embedAt p.chart 1 y z) ∉ realPt '' Icc (-M) (y - e))
    (hcs : c.Simple) (hcf : c.finish = pole) (hq1 : 0 ≤ q1) (hq2 : q2 ≤ 1)
    (hy : realPt y ∉ c.trace)
    (hafter : Disjoint (c.run '' Icc q1 1) (realPt '' Icc (-M) (y - e)))
    (hBf : (∃ n : ℕ, C ∈ MissS (Strip (-M - y) (-e) (N6_3.rad n))) →
      (C.map (translate (y : ℂ))).finish = pole)
    (merge : (C.map (translate (y : ℂ))).Simple → ∀ sB rA : ℝ, sB ∈ unitInterval →
      rA ∈ unitInterval → (C.map (translate (y : ℂ))).run sB = c.run rA →
      (C.map (translate (y : ℂ))).run sB ≠ pole →
      (C.map (translate (y : ℂ))).run sB ≠ (C.map (translate (y : ℂ))).run 0 →
      (C.map (translate (y : ℂ))).trace ⊆
        (C.map (translate (y : ℂ))).run '' Icc 0 sB ∪ c.run '' Icc rA 1 ∪ {pole}) :
    (c, C) ∈ N6_3MeetEvent.mergeEvent M y e := by
  obtain ⟨t, ht, ⟨j, hjJ, hjt⟩, -, hbelow, -⟩ := hland
  have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2⟩
  -- The local chord meets the pole only at its end, not before its finite landing.
  have hfinpre : pole ∉ l.run '' Icc 0 t := by
    rintro ⟨s, hsI, hse⟩
    have hsU : s ∈ unitInterval := ⟨hsI.1, hsI.2.trans ht.2⟩
    have hfin := hlpole ⟨s, hsU, hse⟩
    have hs1 : s = 1 := hls hsU ⟨zero_le_one, le_rfl⟩ (hse.trans hfin.symm)
    have ht1 : t = 1 := le_antisymm ht.2 (hs1 ▸ hsI.2)
    rw [ht1] at hjt
    exact OnePoint.coe_ne_infty _ (hjt.trans hfin)
  have hcl (r : ℝ) (hr : r ∈ unitInterval) : l.run r ∈ closure half := hlh ⟨r, hr, rfl⟩
  have hlU (r : ℝ) (hr : r ∈ Ico 0 t) (hnh : l.run r ∉ half) : l.run r ∈ U := by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]
      show l.start ∈ U
      rw [hl0]
      exact h0U
    · exact hbelow r ⟨h, hr.2⟩ hnh
  have hbefore : ∀ r ∈ Ico 0 t, translate ((1 : ℝ) : ℂ) (l.run r) ∈ half ∪ p.side.physicalRay := by
    intro r hr
    by_cases hh : l.run r ∈ half
    · exact Or.inl (translate_half (by simp) hh)
    · exact Or.inr (hU _ (hlU r hr hh) (hcl r ⟨hr.1, hr.2.le.trans ht.2⟩) hh).1
  have hx1 : (1 : ℝ) ∈ p.side.ray := by
    rw [hs]
    show (0 : ℝ) < Side.sign .right * 1
    simp [Side.sign]
  obtain ⟨s, hsI, hsC, hpreC⟩ := N6_3PrefixTransfer.prefix_transfer_trace_pre hF hp hx1 h0 hw hv
    hC0 hCh hCs hl0 hlh hrec ht hfinpre hbefore
  -- The contact is a point of the chosen subarc.
  obtain ⟨rA, hrA, hcA⟩ := hJ j hjJ
  have hrAI : rA ∈ unitInterval := ⟨hq1.trans hrA.1.le, hrA.2.le.trans hq2⟩
  have hz : translate (y : ℂ) (C.run s) = c.run rA := by
    rw [hsC, ← hjt]
    show translate (y : ℂ) (translate (-(y : ℂ)) (p.chart (translate ((1 : ℝ) : ℂ) (realPt j)))) =
      c.run rA
    rw [N6_3LandMerge.translate_realPt, hcA, translate_translate_neg]
  have hzf : c.run rA ≠ pole := by
    intro h
    have h1 : rA = 1 := hcs hrAI ⟨zero_le_one, le_rfl⟩ (h.trans hcf.symm)
    exact absurd (h1 ▸ hrA.2) (not_lt.2 hq2)
  have hz0 : C.run s ≠ C.start := by
    intro h
    rw [hC0] at h
    apply hy
    rw [← translate_pt_zero y, ← h, hz]
    exact ⟨rA, hrAI, rfl⟩
  have hFhalf : MapsTo (embedAt p.chart 1 y) half half :=
    (translate_half (a := -(y : ℂ)) (by simp)).comp
      ((pocket_chart hp).2.2.1.comp (translate_half (a := ((1 : ℝ) : ℂ)) (by simp)))
  have hpre : ∀ r ∈ Ico 0 s, translate (y : ℂ) (C.run r) ∉ realPt '' Icc (-M) (y - e) := by
    intro r hr
    obtain ⟨u, hu, hFu⟩ := hpreC r hr
    rw [← hFu]
    by_cases hh : l.run u ∈ half
    · rintro ⟨x, -, hx⟩
      have hhalf := translate_half (a := (y : ℂ)) (by simp) (hFhalf hh)
      rw [← hx] at hhalf
      exact realPt_notMem_half x hhalf
    · exact (hU _ (hlU u hu hh) (hcl u ⟨hu.1, hu.2.le.trans ht.2⟩) hh).2
  have hafter' : Disjoint (c.run '' Icc rA 1) (realPt '' Icc (-M) (y - e)) :=
    hafter.mono_left (image_mono (Icc_subset_Icc_left hrA.1.le))
  -- The merged line misses `I`, so the recentred line misses a strip; then it ends at the target.
  have hpole : pole ∉ realPt '' Icc (-M) (y - e) := by
    rintro ⟨x, -, hx⟩
    exact OnePoint.coe_ne_infty _ hx
  have hdis := N6_3MissAfter.disjoint_of_merge hcs hCs merge hsI hrAI hz hzf hz0 hpre hafter' hpole
  have hBtr : (C.map (translate (y : ℂ))).trace = translate (y : ℂ) '' C.trace :=
    N7_1C.trace_map C (N5_2.continuous_translate _)
  have hCd : Disjoint C.trace (realPt '' Icc (-M - y) (-e)) := by
    rw [Set.disjoint_left]
    rintro q hq ⟨x, hx, rfl⟩
    have h1 : translate (y : ℂ) (realPt x) ∈ (C.map (translate (y : ℂ))).trace :=
      hBtr ▸ ⟨realPt x, hq, rfl⟩
    have h2 : translate (y : ℂ) (realPt x) ∈ realPt '' Icc (-M) (y - e) := by
      rw [N6_3LandMerge.translate_realPt]
      exact ⟨x + y, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    exact Set.disjoint_left.1 hdis h1 h2
  exact N6_3LandMerge.mem_mergeEvent hcs hCs hcf (hBf (N6_3StripMiss.exists_missS_strip hCd)) merge
    hsI hrAI hz hzf hz0 hpre hafter'

end IGBlueprint.Lib.N6_3LandCore
