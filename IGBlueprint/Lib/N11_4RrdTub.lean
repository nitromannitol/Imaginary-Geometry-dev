import IGBlueprint.Lib.N11_4RrdBnk
import IGBlueprint.Lib.N11_4RflPath
import IGBlueprint.Lib.N11_4GeoGuard

/-!
# Node 11.4, `ReadStep`: a bank in a tube

`tube_path`: the statement of `N11_4WlkFpt.flankPath_of`, with the same proof, and in addition that the flank, read from the box to the end,
follows the tube.  `tube_time`: by the clause `rise` of `N11_4AdmFix.Guard` the flank has a time `c₁` up to which it is beyond the level
`n + 3/4` of the box, and after which it does not come beyond `n + 5/4`.  `tube_shore`: the two closed sets of such a flank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.R11w.Rrd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rfl

local notation "I" => unitInterval

/-- **The flank which uses a label is a path from the end**, and follows its tube up to the box. -/
theorem tube_path {A : ArcLabel} {e : End} {L : ℝ} (hL : 0 < L) (hE : A.B.valid) {n : ℝ} (hT : Through A.broad e L n)
    {K : Set Curve} (hK : ∀ y ∈ K, Staged e L y) {c : Curve} {h : ℝ} (hc : halfChord c) (sc : c.Simple)
    (hu : A.uses e false (zoomEnd e h c))
    (hs : startIn K e (20 * L) (15 * L) (centralPart A e (zoomEnd e h c))) :
    ∃ s t, FlankPath A e L K (pth e h c.run) s t ∧ 0 < s ∧ s < 1 ∧ A.broad.follows (seg (pth e h c.run) s 0) := by
  have hcc := N11_3Fin.run_cont c
  have hF := pth_cont e h hcc
  have hh := pth_half e h hc
  obtain ⟨u1, -, u3⟩ := hu
  rw [outward_zoom] at u1 u3
  obtain ⟨s, T, a1, a2, a3, a4, a5, a6, a7⟩ := passes_times hE hF u1
  have hsI : s ∈ I := ⟨a1.1, a1.2.trans a2.2⟩
  have hV : centralPart A e (zoomEnd e h c) = seg (pth e h c.run) s 1 := by
    unfold centralPart
    rw [outward_zoom]
    exact (box_times hE hF a1 a2 a3 a4 a5 a6).2.2.2
  rw [hV] at hs
  obtain ⟨r, hr, k1, -, k3⟩ := (N11_4Arr.seg_startIn hF hsI I1 K e _ _).1 hs
  set t := s + (1 - s) * r with ht
  have hst : s ≤ t := by nlinarith [hsI.2, hr.1]
  have htI : t ∈ I := mid_mem hsI I1 hr
  have tr : (seg (pth e h c.run) s 0).trace = pth e h c.run '' Icc 0 s := by
    rw [seg_trace hF hsI I0, uIcc_of_ge hsI.1]
  have fol : (A.broad).follows (seg (pth e h c.run) s 0) := by
    rw [a7, seg_rev hF I0 hsI] at u3
    exact u3
  have hnear : ∀ u ∈ Icc 0 s, pth e h c.run u ∈ e.near (-(4 * L)) := fun u hu => by
    refine follows_near hT.banks fol ?_ (tr ▸ ⟨u, hu, rfl⟩)
    rw [tr]
    rintro _ ⟨v, hv, rfl⟩
    exact hh v ⟨hv.1, hv.2.trans hsI.2⟩
  have hfar : ∀ u ∈ Icc t 1, pth e h c.run u ∉ e.near (-(15 * L)) := fun u hu => by
    rcases hsI.2.eq_or_lt with h1 | h1
    · have : u = t := le_antisymm (hu.2.trans (h1 ▸ hst)) hu.1
      rw [this]
      exact k3 r ⟨le_rfl, hr.2⟩
    · have h2 : 0 < 1 - s := by linarith
      have e1 : s + (1 - s) * ((u - s) / (1 - s)) = u := by rw [mul_div_cancel₀ _ h2.ne']; ring
      rw [← e1]
      refine k3 _ ⟨?_, (div_le_one h2).2 (by linarith [hu.2])⟩
      rw [le_div_iff₀ h2]
      have := hu.1
      rw [ht] at this
      linarith
  have hst' := staged_seg hF hsI htI hst (hK _ k1)
  have oc := outward_ends (e := e) (z := zoomEnd e h c) (N6_5.halfChord_map_dilation hc (Real.exp_pos _))
  rw [outward_zoom, (seg_ends hF I0 I1).1, (seg_ends hF I0 I1).2] at oc
  have hs0 : 0 < s := start_pos (N6_5.halfChord_map_dilation hc (Real.exp_pos _)) hF (outward_zoom e h c) hE a1.1 a3
  have hs1 : s < 1 := by
    refine hsI.2.lt_of_ne fun h1 => ?_
    have h2 : pth e h c.run s ∈ half := hE.2.2 (image_mono (fun _ h => h.1) a3)
    rw [h1, oc.2] at h2
    exact N17_2Comp.pole_not_mem_half ((IGBlueprint.Lib.N11_4F.turn_mem_half e _).1 h2)
  refine ⟨s, t, ⟨hF, pth_inj e h sc, hh, oc.1, oc.2, ⟨a1.1, hst⟩, htI, hnear,
    fun u hu => follows_mem fol (tr ▸ ⟨u, hu, rfl⟩), k1, hfar, fun u hu v hv huv k => ?_⟩, hs0, hs1, fol⟩
  have h1 : s ≤ u := by
    by_contra h1
    exact k (near_mono (by linarith) (hnear u ⟨hu.1, (not_le.1 h1).le⟩))
  rcases le_or_gt v t with h2 | h2
  · exact hst' u ⟨h1, huv.trans h2⟩ v ⟨h1.trans huv, h2⟩ huv k
  · exact not_near_mono (by linarith) (hfar v ⟨h2.le, hv.2⟩)

/-! ### From the frame of the label to the frame of the box -/

theorem zm_zm (e : End) (a b : ℝ) (q : Sph) : zm e a (zm e b q) = zm e (a + b) q := by
  unfold zm
  rw [N11_4GeoA.dil_exp]
  congr 2
  ring_nf

theorem zm_near {e : End} {a d : ℝ} {q : Sph} : zm e a q ∈ e.near d ↔ q ∈ e.near (d + a) := N11_4F.near_dil e a d q

theorem zm_self (e : End) (a : ℝ) (q : Sph) : zm e (-a) (zm e a q) = q := by
  have h := zm_dil e (-a) q
  have e1 : zm e a q = dilation (Real.exp (e.sign * -a)) q := by unfold zm; congr 2; ring
  rw [e1, h]

/-- Beyond a level, up to the closure. -/
theorem near_of_not_bey {e : End} {a b : ℝ} (h : b < a) {q : Sph} (hq : q ∉ bey e a) : q ∈ e.near b := by
  by_contra k
  exact hq (N10_8Fin.not_low_high (by linarith) k)

section
variable {A : ArcLabel} {e : End} {L n s t s₀ t₀ : ℝ} {K : Set Curve} {F : ℝ → Sph}

/-- The time at which the flank goes for good beyond the level `n + 3/4` of the box. -/
theorem tube_time (hF : FlankPath A e L K F s₀ t₀) (hs0 : 0 < s₀)
    (hfol : A.broad.follows (seg F s₀ 0))
    (hrise : ∀ c, A.broad.follows c → c.trace ⊆ closure half → ∀ u ∈ I, ∀ v ∈ I, u ≤ v →
      (movedTo e t c).run u ∈ e.near (s + (n + 5 / 4) * L) → (movedTo e t c).run v ∈ e.near (s + (n + 3 / 4) * L)) :
    ∃ c₁, 0 < c₁ ∧ c₁ ≤ s₀ ∧ (∀ u ∈ Icc 0 c₁, zm e (s - t) (F u) ∉ bey e ((n + 3 / 4) * L)) ∧
      ∀ u ∈ Ioc c₁ s₀, zm e (s - t) (F u) ∉ e.near ((n + 5 / 4) * L) := by
  have hsI : s₀ ∈ I := ⟨hs0.le, hF.s_mem.2.trans hF.t_mem.2⟩
  have hsub : Icc 0 s₀ ⊆ I := Icc_subset_Icc_right hsI.2
  have key : ∀ u v, 0 ≤ u → u ≤ v → v ≤ s₀ → zm e (s - t) (F v) ∈ e.near ((n + 5 / 4) * L) →
      zm e (s - t) (F u) ∈ e.near ((n + 3 / 4) * L) := by
    intro u v hu huv hv h
    have hg := seg_cont hF.cont hsI I0
    have hd : Continuous (dilation (Real.exp (e.sign * t))) := N11_4GeoA.dil_cont _
    obtain ⟨φ, h1, -, h3, -, -, -, h6⟩ := N11_1FinFin.clock_exists (hd.comp_continuousOn hg)
    have hmv : movedTo e t (seg F s₀ 0) = Curve.ofFun (dilation (Real.exp (e.sign * t)) ∘ fun x => F (s₀ + (0 - s₀) * x)) :=
      N11_1FinFin.map_path hg hd.continuousOn
    have hw : ∀ w, 0 ≤ w → w ≤ s₀ → (s₀ - w) / s₀ ∈ I ∧ s₀ + (0 - s₀) * ((s₀ - w) / s₀) = w := fun w h0 h2 =>
      ⟨⟨div_nonneg (by linarith) hs0.le, (div_le_one hs0).2 (by linarith)⟩, by field_simp; ring⟩
    obtain ⟨u1, u2⟩ := hw u hu (huv.trans hv)
    obtain ⟨v1, v2⟩ := hw v (hu.trans huv) hv
    have ev : ∀ w ∈ I, (movedTo e t (seg F s₀ 0)).run (φ w) = dilation (Real.exp (e.sign * t)) (F (s₀ + (0 - s₀) * w)) :=
      fun w hw => by rw [hmv]; exact h6 w hw
    have hl : ∀ (q : Sph) (d : ℝ), dilation (Real.exp (e.sign * t)) q ∈ e.near (s + d) ↔ zm e (s - t) q ∈ e.near d := fun q d => by
      have e1 : dilation (Real.exp (e.sign * t)) q = zm e (-t) q := by unfold zm; congr 2; ring
      rw [e1, zm_near, zm_near]
      rw [show s + d + -t = d + (s - t) by ring]
    have h7 := hrise _ hfol (by
      rw [seg_trace hF.cont hsI I0, uIcc_of_ge hs0.le]
      rintro _ ⟨w, hw, rfl⟩
      exact hF.half w (hsub hw)) (φ ((s₀ - v) / s₀)) (h3 v1) (φ ((s₀ - u) / s₀)) (h3 u1)
      (h1 v1 u1 (div_le_div_of_nonneg_right (by linarith) hs0.le))
    rw [ev _ v1, ev _ u1, u2, v2, hl, hl] at h7
    exact h7 h
  set S : Set ℝ := {u | u ∈ Icc 0 s₀ ∧ zm e (s - t) (F u) ∈ e.near ((n + 5 / 4) * L)} with hS
  have hbd : BddAbove S := ⟨s₀, fun u hu => hu.1.2⟩
  have hend : zm e (s - t) (F 0) ∈ e.near ((n + 5 / 4) * L) := by rw [zm_near, hF.start]; exact end_near _ _
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hs0.le⟩, hend⟩
  have hc : ContinuousOn (fun u => zm e (s - t) (F u)) I := (zm_cont e _).comp_continuousOn hF.cont
  refine ⟨sSup S, ?_, csSup_le ⟨0, h0S⟩ fun u hu => hu.1.2, fun u hu => ?_, fun u hu h => ?_⟩
  · have h1 := (hc 0 I0).eventually ((N10_9Fin.isOpen_near e _).mem_nhds hend)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have h2 : 0 < min (ε / 2) s₀ := lt_min (half_pos hε) hs0
    refine h2.trans_le (le_csSup hbd ⟨⟨h2.le, min_le_right _ _⟩, hb ⟨?_, h2.le, (min_le_right _ _).trans hsI.2⟩⟩)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h2]
    linarith [min_le_left (ε / 2) s₀]
  · have hle : sSup S ≤ s₀ := csSup_le ⟨0, h0S⟩ fun u hu => hu.1.2
    rcases hu.2.lt_or_eq with h | h
    · obtain ⟨v, hv, huv⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ h
      exact near_bey (key u v hu.1 huv.le hv.1.2 hv.2)
    · -- the time itself is a limit
      have h1 : u ∈ closure S := h ▸ csSup_mem_closure ⟨0, h0S⟩ hbd
      have h2 : zm e (s - t) (F u) ∈ closure ((fun u => zm e (s - t) (F u)) '' S) :=
        ((hc u ⟨hu.1, h.le.trans (hle.trans hsI.2)⟩).mono fun w hw => hsub hw.1).mem_closure_image h1
      refine closure_near (closure_mono ?_ h2)
      rintro _ ⟨w, hw, rfl⟩
      exact key w w hw.1.1 le_rfl hw.1.2 hw.2
  · exact not_lt.2 (le_csSup hbd ⟨⟨(le_csSup hbd h0S).trans hu.1.le, hu.2⟩, h⟩) hu.1

/-- The closed patches of a tube but the last. -/
def body (T : Tube) : Set Sph := ⋃ k ∈ {k | k + 1 < T.n}, closure (T.patch k)

theorem body_closed (T : Tube) : IsClosed (body T) :=
  ((finite_lt_nat T.n).subset fun k (hk : k + 1 < T.n) => (by omega : k < T.n)).isClosed_biUnion fun _ _ => isClosed_closure

/-- The high set of a tube of level `m`, moved by `t - s` against the box. -/
def tHi (e : End) (L n m k : ℝ) (T : Tube) : Set Sph :=
  (bey e ((n + 3 / 4) * L))ᶜ ∩ zm e k ⁻¹' (body T ∪ (bey e ((m - 1) * L))ᶜ)

/-- The low set. -/
def tLo (e : End) (L n k : ℝ) (T : Tube) : Set Sph :=
  (e.near ((n + 5 / 4) * L))ᶜ ∩ (zm e k ⁻¹' (body T ∪ (e.near (5 * L))ᶜ) ∪ (e.near (5 * L))ᶜ)

theorem tHi_closed (e : End) (L n m k : ℝ) (T : Tube) : IsClosed (tHi e L n m k T) :=
  (isOpen_bey e _).isClosed_compl.inter
    (((body_closed T).union (isOpen_bey e _).isClosed_compl).preimage (zm_cont e k))

theorem tLo_closed (e : End) (L n k : ℝ) (T : Tube) : IsClosed (tLo e L n k T) :=
  (N10_9Fin.isOpen_near e _).isClosed_compl.inter
    ((((body_closed T).union (N10_9Fin.isOpen_near e _).isClosed_compl).preimage (zm_cont e k)).union
      (N10_9Fin.isOpen_near e _).isClosed_compl)

/-- **The two times and the two sets of a flank in a tube.** -/
theorem tube_shore {m : ℝ} (hL : 0 < L) (hn : 8 ≤ n) (hk : |t - s| ≤ L) (hm : (n + 5 / 4) * L ≤ (m - 1) * L + (t - s))
    (hF : FlankPath A e L K F s₀ t₀) (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hT : Through A.broad e L m) (hK : ∀ y ∈ K, Staged e L y)
    (hfol : A.broad.follows (seg F s₀ 0))
    (hrise : ∀ c, A.broad.follows c → c.trace ⊆ closure half → ∀ u ∈ I, ∀ v ∈ I, u ≤ v →
      (movedTo e t c).run u ∈ e.near (s + (n + 5 / 4) * L) → (movedTo e t c).run v ∈ e.near (s + (n + 3 / 4) * L))
    {P : Set Sph} (hP : ∀ p ∈ P, p ∉ e.near (5 * L)) :
    ∃ c₁ c₂, Shore e L n P (fun u => zm e (s - t) (F u)) (tHi e L n m (t - s) A.broad) (tLo e L n (t - s) A.broad) c₁ c₂ := by
  obtain ⟨c₁, c0, cs, h1, h2⟩ := tube_time hF hs0 hfol hrise
  have hsI : s₀ ∈ I := ⟨hs0.le, hs1.le⟩
  have habs := abs_le.1 hk
  have back : ∀ q, zm e (t - s) (zm e (s - t) q) = q := fun q => by
    rw [show t - s = -(s - t) by ring]; exact zm_self e _ q
  -- the central part and the far part are below `5L` in the frame of the label
  have hcen : ∀ u ∈ Icc s₀ 1, F u ∉ e.near (5 * L) := fun u hu => by
    rcases le_total u t₀ with h | h
    · intro k
      refine disjoint_left.1 (hK _ hF.arc).1 ?_ (subset_closure k)
      rw [seg_trace hF.cont hsI hF.t_mem, uIcc_of_le hF.s_mem.2]
      exact ⟨u, ⟨hu.1, h⟩, rfl⟩
    · exact fun k => hF.far u ⟨h, hu.2⟩ (N10_9Fin.near_mono (by linarith) k)
  have hbel : ∀ u ∈ Ioc c₁ 1, zm e (s - t) (F u) ∉ e.near ((n + 5 / 4) * L) := fun u hu => by
    rcases le_total u s₀ with h | h
    · exact h2 u ⟨hu.1, h⟩
    · intro k
      rw [zm_near] at k
      exact hcen u ⟨h, hu.2⟩ (N10_9Fin.near_mono (by nlinarith [habs.2]) k)
  -- where the last patch lies
  have hlast : ∀ u ∈ Icc 0 s₀, ∃ i < A.broad.n, F u ∈ A.broad.patch i ∧ (i + 1 < A.broad.n ∨ F u ∈ e.near ((m - 1) * L)) := by
    intro u hu
    obtain ⟨i, hi, h⟩ := hF.tube u hu
    refine ⟨i, hi, h, ?_⟩
    by_cases h3 : i + 1 < A.broad.n
    · exact Or.inl h3
    · obtain rfl : i = A.broad.n - 1 := by omega
      exact Or.inr (hT.ends.2.2.1 ⟨h, hF.half u ⟨hu.1, hu.2.trans hs1.le⟩⟩)
  have hbody : ∀ {q : Sph} {i : ℕ}, i + 1 < A.broad.n → q ∈ A.broad.patch i → q ∈ body A.broad := fun hi h =>
    mem_biUnion (show _ ∈ {k | k + 1 < A.broad.n} from hi) (subset_closure h)
  refine ⟨c₁, c₁, c0, le_rfl, cs.trans_lt hs1, fun u hu => near_of_not_bey (by nlinarith) (h1 u hu), fun u hu => ⟨h1 u hu, ?_⟩,
    fun u hu => ⟨hbel u hu, Or.inl ?_⟩, fun u hu k => hbel u hu (N10_9Fin.near_mono (by nlinarith) k), fun p hp => ?_⟩
  · show zm e (t - s) (zm e (s - t) (F u)) ∈ body A.broad ∪ (bey e ((m - 1) * L))ᶜ
    rw [back]
    obtain ⟨i, -, h, h3 | h3⟩ := hlast u ⟨hu.1, hu.2.trans cs⟩
    · exact Or.inl (hbody h3 h)
    · exact Or.inr (near_bey h3)
  · show zm e (t - s) (zm e (s - t) (F u)) ∈ body A.broad ∪ (e.near (5 * L))ᶜ
    rw [back]
    rcases le_total u s₀ with h4 | h4
    · obtain ⟨i, -, h, h3 | h3⟩ := hlast u ⟨c0.le.trans hu.1.le, h4⟩
      · exact Or.inl (hbody h3 h)
      · refine absurd ?_ (hbel u hu)
        rw [zm_near]
        exact N10_9Fin.near_mono (by linarith) h3
    · exact Or.inr (hcen u ⟨h4, hu.2⟩)
  · have h := hP p hp
    exact ⟨⟨fun k => h (N10_9Fin.near_mono (by nlinarith) k), Or.inr h⟩, fun k => h (N10_9Fin.near_mono (by nlinarith) k)⟩

end

end IGBlueprint.R11w.Rrd
