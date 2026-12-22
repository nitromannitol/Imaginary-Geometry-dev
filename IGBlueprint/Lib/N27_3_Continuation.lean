import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N27_3_Continue

/-! Node 27.3, piece `confined`: a matched pair of fresh arcs, matched at every later
incoming meeting, stays matched up to a later time of the first arc. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- What is used of the arc of a sampled ray. -/
structure Arc (U : Set ℂ) (a : Passage) : Prop where
  down : ∀ t ∈ a.I, Iic t ⊆ a.I
  cont : ContinuousOn a.pos a.I
  loc : ∀ t ∈ a.I, a.localArc t
  mem : ∀ t ∈ a.I, a.pos t ∈ U
  tail : ∃ z, Tendsto a.pos atBot (𝓝 z) ∧ ∀ t ∈ a.I, a.pos t ≠ z
  exit : ∃ T₀ : ℝ, ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ B : ℝ, ∀ T : ℝ,
    (∀ y ∈ Ico T₀ T, y ∈ a.I ∧ a.pos y ∈ K) → T ≤ B ∧ T ∈ a.I

theorem injOn_of_fresh {a : Passage} {J : Set ℝ} (hJ : J ⊆ a.I) (h : ∀ y ∈ J, a.fresh y) :
    InjOn a.pos J := by
  have key : ∀ x ∈ J, ∀ y ∈ J, x < y → a.pos x ≠ a.pos y := by
    intro x hx y hy hxy hpos
    refine (h y hy).2.2 (Ioi x) (Ioi_mem_nhds hxy) (subset_closure ?_)
    exact ⟨x, ⟨⟨hJ hx, hxy.le⟩, lt_irrefl x⟩, hpos⟩
  intro x hx y hy hpos
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd hpos (key x hx y hy h1)
  · exact h1
  · exact absurd hpos.symm (key y hy x hx h1)

theorem closure_tail {f : ℝ → ℂ} {z : ℂ} {t : ℝ} (hf : ContinuousOn f (Iic t))
    (h : Tendsto f atBot (𝓝 z)) : closure (f '' Iic t) ⊆ insert z (f '' Iic t) := by
  intro p hp
  by_cases hpz : p = z
  · exact Or.inl hpz
  refine Or.inr ?_
  obtain ⟨Wp, Wz, hWp, hWz, hpW, hzW, hdis⟩ := t2_separation hpz
  obtain ⟨M, hM⟩ := eventually_atBot.1 (h.eventually (hWz.mem_nhds hzW))
  set M' := min M t with hM'
  have hsplit : f '' Iic t ⊆ f '' Iic M' ∪ f '' Icc M' t := by
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x M' with h1 | h1
    · exact Or.inl ⟨x, h1, rfl⟩
    · exact Or.inr ⟨x, ⟨h1, hx⟩, rfl⟩
  have hp' := closure_mono hsplit hp
  rw [closure_union] at hp'
  rcases hp' with h1 | h1
  · exfalso
    obtain ⟨q, hq1, x, hx, hxq⟩ := mem_closure_iff.1 h1 Wp hWp hpW
    exact Set.disjoint_left.1 hdis hq1 (hxq ▸ hM x (le_trans hx (min_le_left _ _)))
  · have hcl : IsClosed (f '' Icc M' t) :=
      (isCompact_Icc.image_of_continuousOn (hf.mono Icc_subset_Iic_self)).isClosed
    rw [hcl.closure_eq] at h1
    exact image_mono Icc_subset_Iic_self h1

theorem injOn_of_corr {a b : Passage} {s u t w : ℝ} {φ : ℝ → ℝ} (h : Corr a b s u t w φ)
    (ha : InjOn a.pos (Icc s u)) : InjOn b.pos (Icc t w) := by
  intro y1 h1 y2 h2 heq
  obtain ⟨x1, hx1, rfl⟩ := h.onto h1
  obtain ⟨x2, hx2, rfl⟩ := h.onto h2
  rw [← h.pos x1 hx1, ← h.pos x2 hx2] at heq
  rw [ha hx1 hx2 heq]

theorem fresh_of_corr {U : Set ℂ} {a b : Passage} {s u v t w : ℝ} {φ : ℝ → ℝ}
    (hb : Arc U b) (huv : u ≤ v) (hvI : Icc s v ⊆ a.I) (hai : InjOn a.pos (Icc s u))
    (hφ : Corr a b s u t w φ) (htI : t ∈ b.I) (hsub : Icc t w ⊆ b.I) (hbt : b.fresh t)
    (hdis : Disjoint (b.pos '' (b.I ∩ Iio t)) (a.earlier v)) :
    ∀ y ∈ Icc t w, b.fresh y := by
  intro y hy
  rcases hy.1.eq_or_lt with h | hty
  · exact h ▸ hbt
  have hbi := injOn_of_corr hφ hai
  refine ⟨hb.loc y (hsub hy), ⟨hsub hy, le_refl y⟩, fun N hN hc => ?_⟩
  have hsplit : (b.I ∩ Iic y) \ N ⊆ Iic t ∪ (Icc t y \ interior N) := by
    rintro x ⟨⟨-, hxy⟩, hxN⟩
    rcases le_total x t with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨⟨h1, hxy⟩, fun h2 => hxN (interior_subset h2)⟩
  have hc' := closure_mono (image_mono hsplit) hc
  rw [image_union, closure_union] at hc'
  have hsubt : Icc t y ⊆ Icc t w := Icc_subset_Icc_right hy.2
  rcases hc' with h1 | h1
  · obtain ⟨z, hz, hne⟩ := hb.tail
    have htail := closure_tail (hb.cont.mono (hb.down t htI)) hz h1
    rcases htail with h2 | ⟨x, hx, hxy⟩
    · exact hne y (hsub hy) h2
    rcases eq_or_lt_of_le (show x ≤ t from hx) with h3 | h3
    · have h4 := hbi (left_mem_Icc.2 (hy.1.trans hy.2)) hy (h3 ▸ hxy)
      exact hty.ne h4
    obtain ⟨x', hx', hφx⟩ := hφ.onto hy
    have h5 : b.pos y ∈ a.earlier v := by
      refine subset_closure ⟨x', ⟨hvI ⟨hx'.1, hx'.2.trans huv⟩, hx'.2.trans huv⟩, ?_⟩
      rw [hφ.pos x' hx', hφx]
    exact Set.disjoint_left.1 hdis ⟨x, ⟨hb.down t htI hx, h3⟩, hxy⟩ h5
  · have hK : IsCompact (Icc t y \ interior N) := isCompact_Icc.diff isOpen_interior
    have hcl : IsClosed (b.pos '' (Icc t y \ interior N)) :=
      (hK.image_of_continuousOn
        (hb.cont.mono (diff_subset.trans (hsubt.trans hsub)))).isClosed
    rw [hcl.closure_eq] at h1
    obtain ⟨x, hx, hxy⟩ := h1
    have h2 := hbi (hsubt hx.1) hy hxy
    exact hx.2 (h2 ▸ mem_interior_iff_mem_nhds.2 hN)

/-- A common initial part of a matching of two pieces. -/
theorem piece_trim {a b : Passage} {u u1 w w1 c : ℝ} (huc : u < c) (hc : c ≤ u1) (hww : w < w1)
    (ha : ContinuousOn a.pos (Icc u u1)) (hi : InjOn a.pos (Icc u c))
    (hb : ContinuousOn b.pos (Icc w w1)) (h : a.piece u u1 = b.piece w w1) :
    ∃ w' ∈ Ioc w w1, a.piece u c = b.piece w w' := by
  have huu : u < u1 := huc.trans_le hc
  obtain ⟨p, hp, hpa⟩ := piece_eq_ofRaw huu.le ha
  obtain ⟨q, hq, hqb⟩ := piece_eq_ofRaw hww.le hb
  rw [hpa, hqb] at h
  have hτm : (c - u) / (u1 - u) ∈ unitInterval :=
    ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (sub_pos.2 huu)).2 (by linarith)⟩
  set τ : I := ⟨_, hτm⟩ with hτ
  have hτ0 : 0 < (τ : ℝ) := div_pos (sub_pos.2 huc) (sub_pos.2 huu)
  have hseg : ∀ x : I, seg u u1 (reach τ x) = seg u c x := fun x => by
    have h1 : (u1 - u) * ((c - u) / (u1 - u)) = c - u := mul_div_cancel₀ _ (sub_pos.2 huu).ne'
    show u + (u1 - u) * ((c - u) / (u1 - u) * x) = u + (c - u) * x
    rw [← mul_assoc, h1]
  have hpi : InjOn p (Iic τ) := by
    intro x hx y hy hxy
    have hmem : ∀ z ∈ Iic τ, seg u u1 z ∈ Icc u c := fun z hz => by
      have h1 : (z : ℝ) ≤ τ := hz
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 huu.le)
      have h3 : (u1 - u) * (τ : ℝ) = c - u := mul_div_cancel₀ _ (sub_pos.2 huu).ne'
      refine ⟨(seg_mem huu.le z).1, ?_⟩
      unfold seg; linarith
    rw [hp, hp] at hxy
    exact (seg_strictMono huu).injective
      (hi (hmem x hx) (hmem y hy) (OnePoint.coe_injective hxy))
  obtain ⟨d, hd, hm⟩ := matchCost_scaled
    (IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq h) hτ0 hpi
  set w' := seg w w1 d with hw'
  have hww' : w < w' := by
    have := mul_pos (sub_pos.2 hww) hd
    rw [hw']; unfold seg; linarith
  have hw1 : w' ≤ w1 := (seg_mem hww.le d).2
  refine ⟨w', ⟨hww', hw1⟩, ?_⟩
  have hsegq : ∀ x : I, seg w w1 (reach d x) = seg w w' x := fun x => by
    show w + (w1 - w) * ((d : ℝ) * x) = w + (w' - w) * x
    have h1 : w' - w = (w1 - w) * d := by rw [hw']; unfold seg; ring
    rw [h1, mul_assoc]
  have h1 : a.piece u c = Curve.ofRaw (scaled p τ) := N17_2Chart.ofFun_eq (fun x => by
    show p (reach τ x) = pt (a.pos (u + (c - u) * x))
    rw [hp, hseg]; rfl)
  have h2 : b.piece w w' = Curve.ofRaw (scaled q d) := N17_2Chart.ofFun_eq (fun x => by
    show q (reach d x) = pt (b.pos (w + (w' - w) * x))
    rw [hq, hsegq]; rfl)
  rw [h1, h2]
  exact Quot.sound hm

theorem Corr.append {a b : Passage} {s u c t w w' : ℝ} {φ ψ : ℝ → ℝ}
    (h1 : Corr a b s u t w φ) (h2 : Corr a b u c w w' ψ) (hsu : s ≤ u) (huc : u ≤ c) :
    Corr a b s c t w' (fun x => if x ≤ u then φ x else ψ x) := by
  have hu1 : u ∈ Icc s u := right_mem_Icc.2 hsu
  have hu2 : u ∈ Icc u c := left_mem_Icc.2 huc
  have hglue : φ u = ψ u := by rw [h1.right, h2.left]
  have hsplit : Icc s c = Icc s u ∪ Icc u c := (Icc_union_Icc_eq_Icc hsu huc).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    show (if x ≤ u then φ x else ψ x) < (if y ≤ u then φ y else ψ y)
    by_cases hyu : y ≤ u
    · rw [if_pos (hxy.le.trans hyu), if_pos hyu]
      exact h1.mono ⟨hx.1, hxy.le.trans hyu⟩ ⟨hy.1, hyu⟩ hxy
    rw [if_neg hyu]
    have huy : u < y := not_le.1 hyu
    by_cases hxu : x ≤ u
    · rw [if_pos hxu]
      have h3 : φ x ≤ φ u := h1.mono.monotoneOn ⟨hx.1, hxu⟩ hu1 hxu
      have h4 : ψ u < ψ y := h2.mono hu2 ⟨huy.le, hy.2⟩ huy
      linarith
    · rw [if_neg hxu]
      exact h2.mono ⟨(not_le.1 hxu).le, hx.2⟩ ⟨huy.le, hy.2⟩ hxy
  · rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact h1.cont.congr fun x hx => if_pos hx.2
    · refine h2.cont.congr fun x hx => ?_
      show (if x ≤ u then φ x else ψ x) = ψ x
      split_ifs with h
      · rw [le_antisymm h hx.1, hglue]
      · rfl
  · show (if s ≤ u then φ s else ψ s) = t
    rw [if_pos hsu, h1.left]
  · show (if c ≤ u then φ c else ψ c) = w'
    split_ifs with h
    · have h3 : c = u := le_antisymm h huc
      rw [h3, hglue, ← h3, h2.right]
    · exact h2.right
  · intro y hy
    by_cases hyw : y ≤ w
    · obtain ⟨x, hx, hxy⟩ := h1.onto ⟨hy.1, hyw⟩
      exact ⟨x, ⟨hx.1, hx.2.trans huc⟩, (if_pos hx.2).trans hxy⟩
    · obtain ⟨x, hx, hxy⟩ := h2.onto ⟨(not_le.1 hyw).le, hy.2⟩
      refine ⟨x, ⟨hsu.trans hx.1, hx.2⟩, ?_⟩
      have hux : ¬ x ≤ u := fun h => by
        have h3 : x = u := le_antisymm h hx.1
        rw [h3, h2.left] at hxy
        exact hyw hxy.ge
      exact (if_neg hux).trans hxy
  · intro x hx
    show a.pos x = b.pos (if x ≤ u then φ x else ψ x)
    split_ifs with h
    · exact h1.pos x ⟨hx.1, h⟩
    · exact h2.pos x ⟨(not_le.1 h).le, hx.2⟩

theorem extend {U : Set ℂ} {a b : Passage} {k s t v : ℝ} (ha : Arc U a) (hb : Arc U b)
    (hsv : s < v) (hvI : Icc s v ⊆ a.I) (hfr : ∀ y ∈ Icc s v, a.fresh y)
    (htI : t ∈ b.I) (hbt : b.fresh t) (hpos : a.pos s = b.pos t)
    (hdis : Disjoint (b.pos '' (b.I ∩ Iio t)) (a.earlier v))
    (h0 : a.matchedOut b k s t)
    (hpers : ∀ u w, a.freshAt b u w → a.matchedIn b k u w → a.matchedOut b k u w) :
    ∃ w ∈ b.I, t < w ∧ a.agreesOn b k s v t w ∧ Icc t w ⊆ b.I ∧
      ∀ y ∈ Icc t w, b.fresh y := by
  have hai : InjOn a.pos (Icc s v) := injOn_of_fresh hvI hfr
  have hac : ContinuousOn a.pos (Icc s v) := ha.cont.mono hvI
  have hsI : s ∈ a.I := hvI (left_mem_Icc.2 hsv.le)
  set M : ℝ → ℝ → Prop := fun u w => w ∈ b.I ∧ t < w ∧ a.agreesOn b k s u t w ∧
    Icc t w ⊆ b.I ∧ (∀ y ∈ Icc t w, b.fresh y) ∧ a.freshAt b u w with hM
  have hsubv : ∀ u, u ≤ v → Icc s u ⊆ Icc s v := fun u hu => Icc_subset_Icc_right hu
  have hmova : ∀ u, u ≤ v → Moving a s u := fun u hu y hy =>
    ha.loc y (hvI (hsubv u hu hy))
  -- A correspondence gives the property `M`.
  have M_of_corr : ∀ u w φ, s < u → u ≤ v → Corr a b s u t w φ → Good a b k s u φ s →
      Icc t w ⊆ b.I → M u w := by
    intro u w φ hsu huv hφ hg hsub
    have htw : t < w := by
      have := hφ.mono (left_mem_Icc.2 hsu.le) (right_mem_Icc.2 hsu.le) hsu
      rwa [hφ.left, hφ.right] at this
    have hfb := fresh_of_corr hb huv hvI (hai.mono (hsubv u huv)) hφ htI hsub hbt hdis
    have huu : u ∈ Icc s u := right_mem_Icc.2 hsu.le
    refine ⟨hsub (right_mem_Icc.2 htw.le), htw, ?_, hsub, hfb,
      hfr u ⟨hsu.le, huv⟩, hfb w (right_mem_Icc.2 htw.le), ?_⟩
    · exact agreesOn_of_corr hsu htw hφ (hac.mono (hsubv u huv)) (hai.mono (hsubv u huv))
        (hb.cont.mono hsub) (hmova u huv) (fun y hy => hb.loc y (hsub hy))
        (left_mem_Icc.2 hsu.le) hg
    · rw [hφ.pos u huu, hφ.right]
  have corr_of_M : ∀ u w, s < u → u ≤ v → M u w →
      ∃ φ, Corr a b s u t w φ ∧ Good a b k s u φ s := by
    intro u w hsu huv h
    obtain ⟨-, htw, hag, hsub, -, -⟩ := h
    exact corr_of_agreesOn hsu htw (hac.mono (hsubv u huv)) (hai.mono (hsubv u huv))
      (hb.cont.mono hsub) (fun y hy => hb.loc y (hsub hy)) hag
  -- `M s w` never holds.
  have not_M_s : ∀ w, ¬ M s w := by
    intro w h
    obtain ⟨-, htw, hag, hsub, hfb, -⟩ := h
    have hcs : ContinuousOn a.pos (Icc s s) := hac.mono (hsubv s hsv.le)
    obtain ⟨p, hp, hpa⟩ := piece_eq_ofRaw le_rfl hcs
    obtain ⟨q, hq, hqb⟩ := piece_eq_ofRaw htw.le (hb.cont.mono hsub)
    have h1 := hag.1
    rw [hpa, hqb] at h1
    have h2 := N19_2.range_subset_of_matchCost
      (IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq h1.symm)
    have h3 : ∀ x, q x = pt (a.pos s) := fun x => by
      obtain ⟨y, hy⟩ := h2 ⟨x, rfl⟩
      rw [← hy, hp]
      simp [seg]
    have h4 := (h3 0).trans (h3 1).symm
    rw [hq, hq] at h4
    have h5 := injOn_of_fresh hsub hfb (seg_mem htw.le 0) (seg_mem htw.le 1)
      (OnePoint.coe_injective h4)
    exact (seg_strictMono htw (show (0 : I) < 1 from zero_lt_one)).ne h5
  -- One step to the right.
  have hstep : ∀ u ∈ Ico s v, ∀ w, (u = s ∧ w = t ∨ M u w) → a.matchedOut b k u w →
      ∃ u' ∈ Ioc u v, ∃ w', M u' w' := by
    intro u hu w hw hout
    obtain ⟨u1, hu1I, w1, hw1I, huu1, hww1, hag⟩ := hout
    set c := min u1 v with hc
    have huc : u < c := lt_min huu1 hu.2
    have hcv : c ≤ v := min_le_right _ _
    have hcu1 : c ≤ u1 := min_le_left _ _
    have hsc : s < c := hu.1.trans_lt huc
    have hau1 : ContinuousOn a.pos (Icc u u1) :=
      ha.cont.mono (Icc_subset_Iic_self.trans (ha.down u1 hu1I))
    have hbsub : Icc w w1 ⊆ b.I := Icc_subset_Iic_self.trans (hb.down w1 hw1I)
    have hiuc : InjOn a.pos (Icc u c) := hai.mono (Icc_subset_Icc hu.1 hcv)
    obtain ⟨w', hw', hpc⟩ := piece_trim huc hcu1 hww1 hau1 hiuc (hb.cont.mono hbsub) hag.1
    have hbsub' : Icc w w' ⊆ b.I := (Icc_subset_Icc_right hw'.2).trans hbsub
    obtain ⟨ψ, hψ⟩ := corr_of_piece_eq huc hw'.1
      (hau1.mono (Icc_subset_Icc_right hcu1)) hiuc (hb.cont.mono hbsub')
      (fun y hy => hb.loc y (hbsub' hy)) hpc
    refine ⟨c, ⟨huc, hcv⟩, w', ?_⟩
    rcases hw with ⟨rfl, rfl⟩ | hw
    · have hg : Good a b k u c ψ u := by
        have hmem : u ∈ Icc u u1 := left_mem_Icc.2 huu1.le
        have hz := hag.2 u hmem w (left_mem_Icc.2 hww1.le) hpos
        set l : Filter (ℝ × ℝ) := 𝓝[Icc u c ×ˢ Icc u c] (u, u) with hl
        have h1 : Tendsto (Prod.fst : ℝ × ℝ → ℝ) l (𝓝[Icc u c] u) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_fst.tendsto (u, u)).mono_left nhdsWithin_le_nhds)
            (eventually_mem_nhdsWithin.mono fun r hr => hr.1)
        have h2 : Tendsto (Prod.snd : ℝ × ℝ → ℝ) l (𝓝[Icc u c] u) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_snd.tendsto (u, u)).mono_left nhdsWithin_le_nhds)
            (eventually_mem_nhdsWithin.mono fun r hr => hr.2)
        have hψu : Tendsto ψ (𝓝[Icc u c] u) (𝓝 w) :=
          hψ.left ▸ hψ.cont u (left_mem_Icc.2 huc.le)
        have hm : Tendsto (fun r : ℝ × ℝ => ((r.1, ψ r.1), (r.2, ψ r.2))) l
            (𝓝 ((u, w), (u, w))) :=
          ((h1.mono_right nhdsWithin_le_nhds).prodMk_nhds (hψu.comp h1)).prodMk_nhds
            ((h2.mono_right nhdsWithin_le_nhds).prodMk_nhds (hψu.comp h2))
        have h3 := eventually_nhdsWithin_iff.1 (hm.eventually hz)
        refine h3.mono fun r hr h4 h5 h6 => ?_
        have hsubr : Icc u c ⊆ Icc u u1 := Icc_subset_Icc_right hcu1
        have hmaps : ∀ x ∈ Icc u c, ψ x ∈ Icc w w1 := fun x hx =>
          Icc_subset_Icc_right hw'.2 (hψ.maps huc.le hx)
        exact hr ⟨h4, h5⟩ (hsubr h4) (hmaps _ h4) (hsubr h5) (hmaps _ h5) h6
          (hψ.mono h4 h5 h6) (hψ.pos _ h4) (hψ.pos _ h5)
      refine M_of_corr c w' ψ huc hcv hψ hg fun y hy => ?_
      exact hbsub' hy
    · have hsu : s < u := lt_of_le_of_ne hu.1 fun h => not_M_s w (h ▸ hw)
      obtain ⟨φ, hφ, hg⟩ := corr_of_M u w hsu hu.2.le hw
      have happ := hφ.append hψ hsu.le huc.le
      refine M_of_corr c w' _ hsc hcv happ ?_ ?_
      · have h1 : ∀ᶠ x in 𝓝 s, x < u := Iio_mem_nhds hsu
        have h2 : ∀ᶠ r in 𝓝 (s, s), r.1 < u ∧ r.2 < u := h1.prod_nhds h1
        filter_upwards [hg, h2] with r hr h3 h4 h5 h6
        rw [if_pos h3.1.le, if_pos h3.2.le]
        exact hr ⟨h4.1, h3.1.le⟩ ⟨h5.1, h3.2.le⟩ h6
      · intro y hy
        rcases le_total y w with h | h
        · exact hw.2.2.2.1 ⟨hy.1, h⟩
        · exact hbsub' ⟨h, hy.2⟩
  -- Closedness.
  have hclosed : IsClosed ({u | u = s ∨ ∃ w, M u w} ∩ Icc s v) := by
    set S := {u | u = s ∨ ∃ w, M u w} ∩ Icc s v with hS
    have hsS : s ∈ S := ⟨Or.inl rfl, left_mem_Icc.2 hsv.le⟩
    have hbdd : BddAbove S := ⟨v, fun x hx => hx.2.2⟩
    have hdown : ∀ u ∈ S, ∀ u' ∈ Icc s u, u' ∈ S := by
      intro u hu u' hu'
      have hu'v : u' ∈ Icc s v := ⟨hu'.1, hu'.2.trans hu.2.2⟩
      rcases hu'.1.eq_or_lt with h | hsu'
      · exact h ▸ hsS
      have hsu : s < u := hsu'.trans_le hu'.2
      rcases hu.1 with h | ⟨w, hw⟩
      · exact absurd h hsu.ne'
      obtain ⟨φ, hφ, hg⟩ := corr_of_M u w hsu hu.2.2 hw
      have hr := hφ.restrict hu'.1 hu'.2
      refine ⟨Or.inr ⟨φ u', M_of_corr u' _ φ hsu' hu'v.2 hr ?_ ?_⟩, hu'v⟩
      · refine hg.mono fun r h h1 h2 h3 => ?_
        exact h ⟨h1.1, h1.2.trans hu'.2⟩ ⟨h2.1, h2.2.trans hu'.2⟩ h3
      · exact (Icc_subset_Icc_right (hφ.maps hsu.le hu').2).trans hw.2.2.2.1
    set U0 := sSup S with hU0
    have hsU : s ≤ U0 := le_csSup hbdd hsS
    have hUv : U0 ≤ v := csSup_le ⟨s, hsS⟩ fun x hx => hx.2.2
    suffices hUS : U0 ∈ S by
      have : S = Icc s U0 := Subset.antisymm
        (fun x hx => ⟨hx.2.1, le_csSup hbdd hx⟩) (fun x hx => hdown U0 hUS x hx)
      rw [this]
      exact isClosed_Icc
    rcases hsU.eq_or_lt with h | hsU
    · exact h ▸ hsS
    have hex : ∀ u ∈ Ioo s U0, ∃ w φ, Corr a b s u t w φ ∧ Good a b k s u φ s ∧
        Icc t w ⊆ b.I := by
      intro u hu
      obtain ⟨u', hu', huu'⟩ := exists_lt_of_lt_csSup ⟨s, hsS⟩ hu.2
      have huS := hdown u' hu' u ⟨hu.1.le, huu'.le⟩
      rcases huS.1 with h | ⟨w, hw⟩
      · exact absurd h hu.1.ne'
      obtain ⟨φ, hφ, hg⟩ := corr_of_M u w hu.1 huS.2.2 hw
      exact ⟨w, φ, hφ, hg, hw.2.2.2.1⟩
    choose! W Φ hC hG hI using hex
    have huv : ∀ u ∈ Ioo s U0, u ≤ v := fun u hu => hu.2.le.trans hUv
    have hbinj : ∀ u ∈ Ioo s U0, InjOn b.pos (Icc t (W u)) := fun u hu =>
      injOn_of_corr (hC u hu) (hai.mono (hsubv u (huv u hu)))
    have htW : ∀ u ∈ Ioo s U0, t < W u := fun u hu => by
      have := (hC u hu).mono (left_mem_Icc.2 hu.1.le) (right_mem_Icc.2 hu.1.le) hu.1
      rwa [(hC u hu).left, (hC u hu).right] at this
    have hcons : ∀ x ∈ Ioo s U0, ∀ y ∈ Ioo s U0, x ≤ y → ∀ x' ∈ Icc s x,
        Φ x x' = Φ y x' := by
      intro x hx y hy hxy x' hx'
      have hx'y : x' ∈ Icc s y := ⟨hx'.1, hx'.2.trans hxy⟩
      have h1 := (hC x hx).maps hx.1.le hx'
      have h2 := (hC y hy).maps hy.1.le hx'y
      have h3 : b.pos (Φ x x') = b.pos (Φ y x') := by
        rw [← (hC x hx).pos x' hx', ← (hC y hy).pos x' hx'y]
      rcases le_total (W x) (W y) with h | h
      · exact hbinj y hy ⟨h1.1, h1.2.trans h⟩ h2 h3
      · exact hbinj x hx h1 ⟨h2.1, h2.2.trans h⟩ h3
    have hWΦ : ∀ x ∈ Ioo s U0, ∀ y ∈ Ioo s U0, x ≤ y → W x = Φ y x := by
      intro x hx y hy hxy
      rw [← hcons x hx y hy hxy x (right_mem_Icc.2 hx.1.le), (hC x hx).right]
    -- the times of `b` stay bounded
    obtain ⟨T₀, hexit⟩ := hb.exit
    set K := b.pos '' Icc (min T₀ t) t ∪ a.pos '' Icc s U0 with hK
    have hKc : IsCompact K :=
      (isCompact_Icc.image_of_continuousOn
        (hb.cont.mono (Icc_subset_Iic_self.trans (hb.down t htI)))).union
        (isCompact_Icc.image_of_continuousOn (hac.mono (hsubv U0 hUv)))
    have hKU : K ⊆ U := by
      rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact hb.mem y (hb.down t htI hy.2)
      · exact ha.mem y (hvI (hsubv U0 hUv hy))
    obtain ⟨B, hB⟩ := hexit K hKc hKU
    have key : ∀ T, (∀ y ∈ Ico t T, ∃ x ∈ Ioo s U0, y ≤ W x) → T ≤ B ∧ T ∈ b.I := by
      intro T hT
      refine hB T fun y hy => ?_
      rcases le_or_gt y t with h | h
      · exact ⟨hb.down t htI h, Or.inl ⟨y, ⟨(min_le_left _ _).trans hy.1, h⟩, rfl⟩⟩
      obtain ⟨x, hx, hyx⟩ := hT y ⟨h.le, hy.2⟩
      have hym : y ∈ Icc t (W x) := ⟨h.le, hyx⟩
      obtain ⟨x', hx', hφx⟩ := (hC x hx).onto hym
      refine ⟨hI x hx hym, Or.inr ⟨x', ⟨hx'.1, hx'.2.trans hx.2.le⟩, ?_⟩⟩
      rw [(hC x hx).pos x' hx', hφx]
    have hWB : BddAbove (W '' Ioo s U0) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (key (W x) fun y hy => ⟨x, hx, hy.2.le⟩).1
    have hne : (W '' Ioo s U0).Nonempty := (nonempty_Ioo.2 hsU).image _
    set Ws := sSup (W '' Ioo s U0) with hWs
    have hWle : ∀ x ∈ Ioo s U0, W x ≤ Ws := fun x hx => le_csSup hWB ⟨x, hx, rfl⟩
    have hWsI : Ws ∈ b.I := by
      refine (key Ws fun y hy => ?_).2
      obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne hy.2
      exact ⟨x, hx, h.le⟩
    have htWs : t < Ws := by
      obtain ⟨x, hx⟩ := nonempty_Ioo.2 hsU
      exact (htW x hx).trans_le (hWle x hx)
    have hbsub : Icc t Ws ⊆ b.I := Icc_subset_Iic_self.trans (hb.down Ws hWsI)
    set φ : ℝ → ℝ := fun x => if x ≤ s then t else if x < U0 then W x else Ws with hφdef
    have hφs : φ s = t := if_pos le_rfl
    have hφU : φ U0 = Ws := by
      simp only [hφdef]
      rw [if_neg (not_le.2 hsU), if_neg (lt_irrefl _)]
    have hφΦ : ∀ y ∈ Ioo s U0, ∀ x ∈ Icc s y, φ x = Φ y x := by
      intro y hy x hx
      rcases hx.1.eq_or_lt with h | h
      · rw [← h, hφs, (hC y hy).left]
      have hxU : x < U0 := hx.2.trans_lt hy.2
      simp only [hφdef]
      rw [if_neg (not_le.2 h), if_pos hxU]
      exact hWΦ x ⟨h, hxU⟩ y hy hx.2
    have hmono : StrictMonoOn φ (Icc s U0) := by
      intro x hx y hy hxy
      have hxU : x < U0 := hxy.trans_le hy.2
      rcases hy.2.eq_or_lt with h | h
      · obtain ⟨x', h1, h2⟩ := exists_between hxU
        have hx' : x' ∈ Ioo s U0 := ⟨hx.1.trans_lt h1, h2⟩
        rw [h, hφU, hφΦ x' hx' x ⟨hx.1, h1.le⟩]
        have h3 := (hC x' hx').mono ⟨hx.1, h1.le⟩ (right_mem_Icc.2 hx'.1.le) h1
        rw [(hC x' hx').right] at h3
        exact h3.trans_le (hWle x' hx')
      · have hy' : y ∈ Ioo s U0 := ⟨hx.1.trans_lt hxy, h⟩
        rw [hφΦ y hy' x ⟨hx.1, hxy.le⟩, hφΦ y hy' y (right_mem_Icc.2 hy.1)]
        exact (hC y hy').mono ⟨hx.1, hxy.le⟩ (right_mem_Icc.2 hy.1) hxy
    have hφle : ∀ x ∈ Icc s U0, φ x ≤ Ws := fun x hx => by
      rw [← hφU]
      exact hmono.monotoneOn hx (right_mem_Icc.2 hsU.le) hx.2
    have hcont : ContinuousOn φ (Icc s U0) := by
      intro x hx
      rcases hx.2.eq_or_lt with h | h
      · rw [h]
        show Tendsto φ (𝓝[Icc s U0] U0) (𝓝 (φ U0))
        rw [hφU, tendsto_order]
        refine ⟨fun l hl => ?_, fun m hm => ?_⟩
        · obtain ⟨_, ⟨y, hy, rfl⟩, hly⟩ := exists_lt_of_lt_csSup hne hl
          have hyI : y ∈ Icc s U0 := ⟨hy.1.le, hy.2.le⟩
          have hy1 : φ y = W y := by
            rw [hφΦ y hy y (right_mem_Icc.2 hy.1.le), (hC y hy).right]
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Ioi_mem_nhds hy.2)] with x' hx' hyx'
          exact hly.trans (hy1 ▸ hmono hyI hx' hyx')
        · filter_upwards [self_mem_nhdsWithin] with x' hx'
          exact (hφle x' hx').trans_lt hm
      · obtain ⟨y, h1, h2⟩ := exists_between h
        have hy : y ∈ Ioo s U0 := ⟨hx.1.trans_lt h1, h2⟩
        have h3 : ContinuousWithinAt φ (Icc s y) x :=
          ((hC y hy).cont.congr (hφΦ y hy)) x ⟨hx.1, h1.le⟩
        refine h3.mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds h1)] with x' hx' hx'y
        exact ⟨hx'.1, le_of_lt hx'y⟩
    have honto : SurjOn φ (Icc s U0) (Icc t Ws) := by
      have := intermediate_value_Icc hsU.le hcont
      rwa [hφs, hφU] at this
    have hmaps : MapsTo φ (Icc s U0) (Icc t Ws) := fun x hx =>
      ⟨hφs ▸ hmono.monotoneOn (left_mem_Icc.2 hsU.le) hx hx.1, hφle x hx⟩
    have hposφ : ∀ x ∈ Icc s U0, a.pos x = b.pos (φ x) := by
      have hlt : ∀ x ∈ Ico s U0, a.pos x = b.pos (φ x) := by
        intro x hx
        obtain ⟨y, h1, h2⟩ := exists_between (max_lt hx.2 hsU)
        have hy : y ∈ Ioo s U0 := ⟨(le_max_right _ _).trans_lt h1, h2⟩
        have hxy : x ∈ Icc s y := ⟨hx.1, (le_max_left _ _).trans h1.le⟩
        rw [hφΦ y hy x hxy]
        exact (hC y hy).pos x hxy
      intro x hx
      rcases hx.2.eq_or_lt with h | h
      swap
      · exact hlt x ⟨hx.1, h⟩
      rw [h]
      have hUI : U0 ∈ Icc s U0 := right_mem_Icc.2 hsU.le
      have hne' : (𝓝[Ico s U0] U0).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hsU.ne]
        exact hUI
      have h1 : Tendsto a.pos (𝓝[Ico s U0] U0) (𝓝 (a.pos U0)) :=
        ((hac.mono (hsubv U0 hUv)) U0 hUI).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
      have h2 : ContinuousOn (fun x => b.pos (φ x)) (Icc s U0) :=
        (hb.cont.mono hbsub).comp hcont hmaps
      have h3 : Tendsto (fun x => b.pos (φ x)) (𝓝[Ico s U0] U0) (𝓝 (b.pos (φ U0))) :=
        (h2 U0 hUI).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
      exact tendsto_nhds_unique h1 (h3.congr' (eventually_mem_nhdsWithin.mono
        fun x hx => (hlt x hx).symm))
    have hcorr : Corr a b s U0 t Ws φ := ⟨hmono, hcont, hφs, hφU, honto, hposφ⟩
    have hgood : Good a b k s U0 φ s := by
      obtain ⟨y, h1, h2⟩ := exists_between hsU
      have hy : y ∈ Ioo s U0 := ⟨h1, h2⟩
      have h3 : ∀ᶠ x in 𝓝 s, x < y := Iio_mem_nhds h1
      have h4 : ∀ᶠ r in 𝓝 (s, s), r.1 < y ∧ r.2 < y := h3.prod_nhds h3
      filter_upwards [hG y hy, h4] with r hr h5 h6 h7 h8
      have h9 : r.1 ∈ Icc s y := ⟨h6.1, h5.1.le⟩
      have h10 : r.2 ∈ Icc s y := ⟨h7.1, h5.2.le⟩
      rw [hφΦ y hy _ h9, hφΦ y hy _ h10]
      exact hr h9 h10 h8
    exact ⟨Or.inr ⟨Ws, M_of_corr U0 Ws φ hsU hUv hcorr hgood hbsub⟩, hsU.le, hUv⟩
  obtain ⟨w, hwI, htw, hag, hsub, hfb⟩ :=
    continue_match hsv h0 hpers hclosed hstep hsI htI
  exact ⟨w, hwI, htw, hag, hsub, hfb⟩

end IGBlueprint.Lib.N27_3
