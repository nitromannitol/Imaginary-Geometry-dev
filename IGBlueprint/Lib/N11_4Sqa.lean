import IGBlueprint.Lib.N11_4SqaCap
import IGBlueprint.Lib.N11_4MiddleRoot

/-! # Node 11.4, the middle of a walk: `ShutStep`

`shutStep`: a gate which is cut can be shut. The new chord lives in the part before the gate with the open rectangle; its chart is the one of the side of the end line
which touches `0`, its word is the moved word, the core is the chart of the part before the middle line. The bounds do not change. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not half_cases Inv_spec)
open IGBlueprint.Lib.N14_1FinTrcLst (real_inj real_pole real_zero)
open IGBlueprint.Lib.N11_4Sqb (strip strip_sub front_pt)
open IGBlueprint.Lib.N9_3Fin (Cht)

/-- The gate condition from the physical picture, for every `δ`. -/
theorem clear_of {G : Gate} {d : ChordData} {δ a : ℝ} (hδ0 : 0 < δ) (hG : Rails G d) (hd : d.good) {P : ℂ → Sph} (hP : EqOn (d.f ∘ G) P withRails)
    (ha : a ∈ Icc (min δ 1) 1) (hPd : DifferentiableOn ℂ (value ∘ P ∘ N11_4.stretch a) (rectA a))
    (hδ : δ ≤ ‖deriv (value ∘ P ∘ N11_4.stretch a) rCenter‖ / ‖(value ∘ P ∘ N11_4.stretch a) rCenter‖) : clearW G d δ := by
  have a0 : 0 < a := (lt_min hδ0 one_pos).trans_le ha.1
  rcases le_or_gt δ 1 with h | h
  · rw [min_eq_left h] at ha
    exact clearW_of_rails hG hd hP ha a0 hPd hδ
  · rw [min_eq_right h.le] at ha
    obtain rfl : a = 1 := le_antisymm ha.2 ha.1
    obtain ⟨c1, c2, c3, c4, a', ha', c5, -⟩ := clearW_of_rails hG hd hP ha a0 hPd (h.le.trans hδ)
    rw [min_self] at ha'
    obtain rfl : a' = 1 := le_antisymm ha'.2 ha'.1
    refine ⟨c1, c2, c3, c4, 1, ⟨min_le_right _ _, le_rfl⟩, c5, ?_⟩
    have he : value ∘ d.f ∘ G ∘ N11_4.stretch 1 =ᶠ[𝓝 rCenter] value ∘ P ∘ N11_4.stretch 1 := by
      filter_upwards [(isOpen_rectA 1).mem_nhds (rCenter_rectA a0)] with z hz
      exact congrArg value (hP (N11_4Tfr.rect_sub (stretch_rectA a0 hz)))
    show δ ≤ ‖deriv (value ∘ d.f ∘ G ∘ N11_4.stretch 1) rCenter‖ / ‖(value ∘ d.f ∘ G ∘ N11_4.stretch 1) rCenter‖
    rw [he.deriv_eq, he.eq_of_nhds]; exact hδ

theorem cht_ext {f ψ : SphereMap} {R : Region} (hf : Extended f half R) (hR : R ⊆ half) (hψ : Cht ψ) :
    Extended (f ∘ ψ) half ((f ∘ ψ) '' half) ∧ (f ∘ ψ) '' half ⊆ R := by
  have hs : ψ '' half ⊆ half := hψ.up.image_subset
  have hb := hf.1.2.2.1
  have hsub : (f ∘ ψ) '' half ⊆ R := by rintro _ ⟨q, hq, rfl⟩; exact hb.mapsTo (hψ.up hq)
  have hc : ContinuousOn (f ∘ ψ) (closure half) := hf.2.comp hψ.cont hψ.maps
  have hO : IsOpen ((f ∘ ψ) '' half) := by rw [image_comp]; exact N11_4Tfr.chart_open hf hR hs hψ.isOpen_image
  refine ⟨⟨⟨hf.1.1, ⟨hO, hf.1.1.2.image _ (hc.mono subset_closure)⟩, (hb.injOn.comp (hψ.inj.mono subset_closure) hψ.up).bijOn_image,
    hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩, hsub⟩
  have hz' : z ∈ H := N17_2Chart.mem_half.1 hz
  have hH : IsOpen H := N1_1.isOpen_H
  have h1 : DifferentiableAt ℂ (localCoord ψ) z := (hψ.diff z hz').differentiableAt (hH.mem_nhds hz')
  have h2 : DifferentiableAt ℂ (localCoord f) (localCoord ψ z) := by
    have hw : pt (localCoord ψ z) ∈ half := ⟨_, hψ.mapsH hz', rfl⟩
    exact hf.1.2.2.2.2 _ hw fun e => N14_1FinTrcFwd.pole_not (hR (e ▸ hb.mapsTo hw))
  refine (h2.comp z h1).congr_of_eventuallyEq ?_
  filter_upwards [hH.mem_nhds hz'] with y hy
  show value (f (ψ (pt y))) = value (f (pt (localCoord ψ y)))
  rw [← hψ.pt_eq hy]

theorem cht_self {χ : SphereMap} (h : Cht χ) : Extended χ half (χ '' half) := by
  refine ⟨⟨⟨N17_2Far.isOpen_half, half_ne, conn_half⟩, ⟨h.isOpen_image, half_ne.image _, img_conn h⟩, (h.inj.mono subset_closure).bijOn_image,
    h.cont.mono subset_closure, fun z hz _ => ?_⟩, h.cont⟩
  have hz' : z ∈ H := N17_2Chart.mem_half.1 hz
  exact (h.diff z hz').differentiableAt (N1_1.isOpen_H.mem_nhds hz')

variable {far : Bool} {δ : ℝ} {d : ChordData} {g : ℂ → Sph} {G : Gate} {ψ : SphereMap} {S : Set ℝ} {h : ℝ → ℝ} {w' : Word}

/-- **The data of a shut gate.** -/
theorem exists_pk {N : ℕ} {B : ℝ} (hB : 0 < B) (hd : d.good) (hb : d.bounded N B) (hc : Cuts far δ d g) :
    ∃ (G : Gate) (ψ : SphereMap) (S : Set ℝ) (h : ℝ → ℝ) (w' : Word), Pk far δ d g G ψ S h w' ∧ LiftOf d g G ∧ Tight w' ∧ (shc d ψ w').bounded N B ∧
      (∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ ψ (pt p) = G rCenter) ∧ (pole ∈ closure (Fr G) ↔ far = false) ∧
      ∃ a b : ℝ, G ⟨0, 0⟩ = realPt a ∧ G ⟨0, 1⟩ = realPt b ∧ (far = false → 0 < a * b) ∧ (far = true → a * b < 0) := by
  obtain ⟨G, L, ge, hl⟩ := exists_lg hd hc
  have fe := (front_eq hd L ge).1
  have near : pt 0 ∈ closure (Fr G) := by rw [← fe]; exact hc.front
  have side : pole ∈ closure (Fr G) ↔ far = false := by rw [← fe]; exact hc.side
  have mem : ∀ x c : ℝ, |x| ≤ 4 → (c = 0 ∨ c = 1) → (⟨x, c⟩ : ℂ) ∈ long := fun x c hx hc => ⟨hx, by rcases hc with rfl | rfl <;> simp⟩
  obtain ⟨a, a0, ha⟩ := L.line ⟨0, 0⟩ (mem 0 0 four_zero (.inl rfl)) (.inl rfl)
  obtain ⟨b, b0, hb'⟩ := L.line ⟨0, 1⟩ (mem 0 1 four_zero (.inr rfl)) (.inr rfl)
  obtain ⟨a4, -, ha4⟩ := L.line ⟨4, 0⟩ (mem 4 0 four_four (.inl rfl)) (.inl rfl)
  obtain ⟨b4, -, hb4⟩ := L.line ⟨4, 1⟩ (mem 4 1 four_four (.inr rfl)) (.inr rfl)
  obtain ⟨sF, sT⟩ := L.far_sign a0 b0 ha hb' near side
  have s1 := L.sign (.inl rfl) four_zero four_four ha ha4
  have s2 := L.sign (.inr rfl) four_zero four_four hb' hb4
  have s3 : 0 < (a4 * b4) * (a * b) := by nlinarith [mul_pos s1 s2]
  obtain ⟨ψ₀, S, h₀, H₀⟩ := L.arc_side (far := far) four_four ha4 hb4 (fun e => pos_of_mul_pos_left s3 (sF e).le) fun e => by
    have := sT e
    by_contra k
    nlinarith [mul_nonneg (not_lt.1 k) (neg_nonneg.2 this.le)]
  have rm : G rCenter ∈ ψ₀ '' half := by rw [L.wide near H₀]; exact .inr ⟨_, N11_4.rCenter_rect, rfl⟩
  obtain ⟨ψ, h, H, -, hp⟩ := H₀.norm rm
  have ch : G ⟨4, 1/2⟩ ∈ half := L.up _ ⟨four_four, by norm_num⟩
  obtain ⟨w', w1, w2, w3, w4, w5, w6⟩ := exists_moved hd.1 H.ord H.org H.mono H.hzero fun u hu e => by
    rcases H.img u hu with k | ⟨-, k⟩
    · rw [e, real_zero, H.zero, ← real_zero] at k; exact (real_inj k).symm
    · rw [e, real_zero, H.zero, ← real_zero] at k; exact absurd ch (by rw [← k]; exact real_not 0)
  refine ⟨G, ψ, S, h, w', ⟨hd, hc, L, ge, near, H, w1, w5, w6⟩, hl, w2, fun s => ⟨(w3 s).trans (hb s).1, fun r _ => ?_⟩, hp, side, a, b, ha, hb', sF, sT⟩
  show |w'.cum s r| ≤ B
  rcases w4 s r with k | ⟨r', hr', k⟩
  · rw [k, abs_zero]; exact hB.le
  · rw [k]; exact (hb s).2 r' hr'

theorem Pk.rails (P : Pk far δ d g G ψ S h w') : Rails (bk ψ G) (shc d ψ w') where
  cont := P.bk_cont.mono withRails_sub_long
  inj := P.bk_inj.mono withRails_sub_long
  maps := P.bk_up
  rails := fun z hz => by
    have hl := withRails_sub_long hz.1
    have hn : z ≠ ⟨4, 1/2⟩ := fun e => by have := hz.1.1; rw [e] at this; norm_num at this
    obtain ⟨x, e⟩ := P.bk_real hl ((not_rect hz).imp_right .inl) hn
    obtain ⟨h1, h2⟩ := P.free hl hn e
    rcases lt_or_gt_of_ne h1 with k | k
    · exact ⟨.left, x, show (0 : ℝ) < -1 * x by linarith, e, h2⟩
    · exact ⟨.right, x, show (0 : ℝ) < 1 * x by linarith, e, h2⟩

theorem Pk.pic (P : Pk far δ d g G ψ S h w') {z : ℂ} (hz : z ∈ long) : (shc d ψ w').f (bk ψ G z) = g z := by
  show d.f (ψ (bk ψ G z)) = g z
  rw [P.bk_eq hz]; exact P.ge hz

theorem Pk.good' (P : Pk far δ d g G ψ S h w') : (shc d ψ w').good := by
  obtain ⟨h1, h2⟩ := cht_ext P.good.2.1 P.good.2.2 P.H.cht
  exact ⟨P.ready, h1, h2.trans P.good.2.2⟩

/-- **The partition of the new chord.** -/
theorem Pk.part (P : Pk far δ d g G ψ S h w') (hδ : 0 < δ) {N : ℕ} {B : ℝ} (hb : (shc d ψ w').bounded N B) {χ : SphereMap} {S' : Set ℝ} {h' : ℝ → ℝ}
    (H : Sd far (bk ψ G '' arc 0) (bk ψ G ⟨0, 1/2⟩) χ S' h') (hF : ψ '' (χ '' half) = Fr G) :
    Partition.validW (⟨shc d ψ w', χ, fun _ => bk ψ G⟩ : Partition 1) N B δ := by
  refine ⟨P.good', hb, fun _ => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij, ⟨⟨cht_self H.cht, H.zero, rfl⟩, H.cht.inj⟩, ?_, fun _ z hz => ?_⟩
  · obtain ⟨a, ha, h1, h2⟩ := P.cuts.conf
    exact clear_of hδ P.rails P.good' (fun z hz => P.pic (withRails_sub_long hz)) ha h1 h2
  · have e : (⟨shc d ψ w', χ, fun _ => bk ψ G⟩ : Partition 1).wall = bk ψ G '' arc 0 := by
      rw [arc_zero]; exact iUnion_const (ι := Fin 1) (bk ψ G '' transverse)
    rw [e]; exact H.comp (mid_arc 0)
  · have hl := rect_sub_long hz
    show bk ψ G z ∈ χ '' half ↔ z.re < 0
    constructor
    · intro k
      have h1 : G z ∈ Fr G := by rw [← hF, ← P.bk_eq hl]; exact ⟨_, k, rfl⟩
      rcases lt_trichotomy z.re 0 with h2 | h2 | h2
      · exact h2
      · exact absurd ⟨z, ⟨h2, hl.2⟩, rfl⟩ (connectedComponentIn_subset _ _ h1).2
      · exact absurd h1 (P.L.hi (rect_strip hz) h2)
    · intro k
      have h1 := P.L.lo (rect_strip hz) k
      rw [← hF] at h1
      obtain ⟨p, hp, e⟩ := h1
      rw [P.H.cht.inj (P.bk_cl hl) (subset_closure (H.cht.up.image_subset hp)) ((P.bk_eq hl).trans e.symm)]
      exact hp

/-- **The change of charts fits.** -/
theorem Pk.fit (P : Pk far δ d g G ψ S h w') (hs : pole ∈ closure (Fr G) ↔ far = false) {χ : SphereMap} {S' : Set ℝ} {h' : ℝ → ℝ}
    (H : Sd far (bk ψ G '' arc 0) (bk ψ G ⟨0, 1/2⟩) χ S' h') (hF : ψ '' (χ '' half) = Fr G) :
    Fit d (⟨shc d ψ w', χ, fun _ => bk ψ G⟩ : Partition 1) ψ := by
  set Q : Partition 1 := ⟨shc d ψ w', χ, fun _ => bk ψ G⟩ with hQ
  have cQ : closure Q.common = χ '' closure half := closure_img H.cht
  have sub1 : closure Q.common ⊆ closure half := closure_mono H.cht.up.image_subset
  have dom : fitDom Q ⊆ closure half := by
    refine union_subset sub1 (iUnion_subset fun _ => ?_)
    rintro _ ⟨z, hz, rfl⟩; exact P.bk_cl (withRails_sub_long hz)
  have inn : fitInt Q ⊆ half := by
    refine union_subset H.cht.up.image_subset (iUnion_subset fun _ => ?_)
    rintro _ ⟨z, hz, rfl⟩; exact P.bk_up hz
  have bdy : ∀ w ∈ closure Q.common, w ∉ half → ψ w ∉ half := fun w hw hn hh => by
    obtain ⟨t, ht, e⟩ := P.H.bdry (mid_arc 4) w (sub1 hw) hn hh
    have h1 : ψ w ∈ closure (Fr G) := by
      rw [← hF]
      exact ((P.H.cht.cont w (sub1 hw)).mono (H.cht.up.image_subset.trans subset_closure)).mem_closure_image hw
    rcases P.L.front_cl ⟨h1, hh⟩ with k | ⟨t', ht', e'⟩
    · exact (P.L.front_off k).2 ⟨t, ht, e⟩
    · have h2 := P.L.inj (arc_long four_four ht) (arc_long four_zero ht') (e.trans e'.symm)
      have h3 := ht.1
      rw [h2, ht'.1] at h3; norm_num at h3
  have gate : ∀ z ∈ withRails \ rect, bk ψ G z ∉ half ∧ ψ (bk ψ G z) ∉ half ∧ ∃ v : ℝ, v ≠ 0 ∧ G z = realPt v := fun z hz => by
    obtain ⟨v, v0, e⟩ := P.L.line z (withRails_sub_long hz.1) (not_rect hz)
    obtain ⟨s, x, -, e', -⟩ := P.rails.rails z hz
    exact ⟨by rw [e']; exact real_not x, by rw [P.bk_eq (withRails_sub_long hz.1), e]; exact real_not v, v, v0, e⟩
  refine ⟨fun _ _ => rfl, P.H.cht.cont.mono dom, P.H.cht.inj.mono dom, fun p hp => P.H.cht.up (inn hp), fun z hz => ?_, bdy, P.H.zero, fun _ z hz => ?_,
    fun w hw hn => P.read (sub1 hw) hn (bdy w hw hn), fun _ z hz => ?_, ?_⟩
  · have hz' : z ∈ IGBlueprint.H := N17_2Chart.mem_half.1 (inn hz)
    exact (P.H.cht.diff z hz').differentiableAt (N1_1.isOpen_H.mem_nhds hz')
  · obtain ⟨-, -, v, v0, e⟩ := gate z hz
    have hl := withRails_sub_long hz.1
    have hm : v ∉ d.w.marks := fun k => P.cuts.marks v k ⟨z, hl, by rw [← P.ge hl]; exact congrArg d.f e⟩
    have e' : ψ (bk ψ G z) = realPt v := by rw [P.bk_eq hl, e]
    rcases lt_or_gt_of_ne v0 with k | k
    · exact ⟨.left, v, show (0 : ℝ) < -1 * v by linarith, e', hm⟩
    · exact ⟨.right, v, show (0 : ℝ) < 1 * v by linarith, e', hm⟩
  · obtain ⟨h1, h2, -⟩ := gate z hz
    exact P.read (P.bk_cl (withRails_sub_long hz.1)) h1 h2
  · cases far
    · left
      refine ⟨?_, P.H.topF rfl⟩
      rw [cQ]; exact ⟨pole, N4_5.pole_mem_closure_half, H.topF rfl⟩
    · right
      refine ⟨0, ?_, ?_⟩
      · show pole ∈ connectedComponentIn (closure half \ bk ψ G '' transverse) (bk ψ G (1 + rCenter))
        rw [rc_one, ← arc_zero]
        have m4 : (⟨4, 1/2⟩ : ℂ) ∈ long := ⟨four_four, by norm_num⟩
        have e4 : bk ψ G ⟨4, 1/2⟩ = pole :=
          P.H.cht.inj (P.bk_cl m4) N4_5.pole_mem_closure_half ((P.bk_eq m4).trans (P.H.topT rfl).symm)
        have sl : {z ∈ strip | 0 < z.re} ⊆ long := fun _ h => strip_sub h.1
        refine (hi_conn.image (bk ψ G) (P.bk_cont.mono sl)).subset_connectedComponentIn ⟨_, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩ ?_
          ⟨⟨4, 1/2⟩, ⟨⟨four_four, by norm_num⟩, by norm_num⟩, e4⟩
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨P.bk_cl (sl hz), ?_⟩
        rintro ⟨t, ht, e⟩
        have h1 := P.bk_inj (arc_long four_zero ht) (sl hz) e
        exact hz.2.ne' (h1 ▸ ht.1)
      · show pole ∈ connectedComponentIn (closure half \ (ψ ∘ bk ψ G) '' transverse) (ψ (bk ψ G (1 + rCenter)))
        have m1 : (⟨1, 1/2⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
        have e1 : (ψ ∘ bk ψ G) '' transverse = G '' arc 0 := by
          rw [← arc_zero]; exact image_congr fun z hz => P.bk_eq (arc_long four_zero hz)
        rw [rc_one, P.bk_eq m1, e1]
        exact P.L.pole_cap fun k => absurd (hs.1 k) (by simp)

/-- **`ShutStep`.** -/
theorem shutStep : ShutStep := by
  intro N B δ hB hδ
  refine ⟨N, B, le_rfl, le_rfl, fun far d g hd hb hc => ?_⟩
  obtain ⟨G, ψ, S, h, w', P, hl, tw, hb', ⟨p, p1, p2, p3⟩, hs, a, b, ha, hb1, sF, sT⟩ := exists_pk hB hd hb hc
  obtain ⟨χ, S', h', H, hF, q, q1, q2, q3⟩ := P.exists_core ha hb1 sF sT
  set Q : Partition 1 := ⟨shc d ψ w', χ, fun _ => bk ψ G⟩ with hQ
  have V := pair_validW (P.part hδ hb' H hF) (P.fit hs H hF) hδ hd hb
  have fr := (front_eq hd P.L P.ge).2
  have pf : d.f '' (ψ '' (χ '' half)) = frontOf d.region g := by rw [hF, fr]
  have mf : (⟨-1, 1/2⟩ : ℂ) ∈ long := strip_sub front_pt
  have m4 : (⟨4, 1/2⟩ : ℂ) ∈ long := ⟨four_four, by norm_num⟩
  refine ⟨pair d Q ψ, rfl, V, ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨tw, ⟨p, p1, p2, ?_⟩, ⟨q, q1, q2, ?_⟩, ?_⟩⟩
  · intro t z hz
    cases t <;> exact P.pic (withRails_sub_long hz)
  · intro t
    cases t
    · show d.f '' ((ψ ∘ χ) '' half) = _
      rw [image_comp]; exact pf
    · show (d.f ∘ ψ) '' (χ '' half) = _
      rw [image_comp]; exact pf
  · show (d.f ∘ ψ) '' half = frontOf d.region g ∪ g '' rect
    rw [image_comp, P.wide, image_union, fr, ← image_comp]
    exact congrArg (frontOf d.region g ∪ ·) (image_congr fun z hz => P.ge (rect_sub_long hz))
  · show d.f (ψ (pt 0)) = d.f (pt 0)
    rw [P.H.zero]
  · intro v hv v0
    obtain ⟨u, hu, u0, huS, e⟩ := P.mrk v hv v0
    rcases P.H.img u huS with k | ⟨-, k⟩
    · right
      refine ⟨u, hu, u0, ?_⟩
      show d.f (ψ (realPt v)) = d.f (realPt u)
      rw [← e, k]
    · left
      show d.f (ψ (realPt v)) = _
      rw [← e, k]; exact P.ge m4
  · intro e
    refine ⟨?_, H.topF e⟩
    show ψ (χ pole) = pole
    rw [H.topF e, P.H.topF e]
  · intro e
    show d.f (ψ pole) = _
    rw [P.H.topT e]; exact P.ge m4
  · intro s v hv _ y hy hn e x hx
    exact P.ends hv hy hn e hx
  · show d.f (ψ (pt p)) = _
    rw [p3]; exact P.ge (rect_sub_long N11_4.rCenter_rect)
  · show d.f (ψ (χ (pt q))) = _
    rw [q3, P.bk_eq mf]; exact P.ge mf
  · intro e t
    have k : χ pole = bk ψ G rCenter := by rw [H.topT e, rc_eq]
    cases t
    · exact congrArg ψ k
    · exact k

end IGBlueprint.Lib.N11_4Sqa
