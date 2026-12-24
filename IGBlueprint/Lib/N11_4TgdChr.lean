import IGBlueprint.Lib.N11_4TgdSid

/-! # Node 11.4, the readings of the alternative chord: one chart with its two gates

`Ch`: a chart `f` of `V` with the lifts `g` of the two gates `P`, the hull `H` and the crossing `C`; `Wp` is the part of `V` off the gates seen from the base point, `Up` the one
which is also off the hull. Here: the halves of the gates (`lo_up`), the germs of `Up` at the visible points (`vis`), the sides of the rails (`rail_sgn`), and `cross4`. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr
open IGBlueprint.Lib.N11_4Rch (pt_half)

/-- **Two crossing ways.** -/
theorem cross4 {s : Side} {r t R M : ℝ} (h1 : r < t) (h2 : t < R) (h3 : R < M) {G Z : Set ℂ} (hG : IsCompact G) (cG : IsPreconnected G)
    (g1 : ((s.sign * r : ℝ) : ℂ) ∈ G) (g2 : ((s.sign * R : ℝ) : ℂ) ∈ G)
    (iG : ∀ z ∈ G, z = ((s.sign * r : ℝ) : ℂ) ∨ z = ((s.sign * R : ℝ) : ℂ) ∨ 0 < z.im) (hZ : IsCompact Z) (cZ : IsPreconnected Z)
    (z1 : ((s.sign * t : ℝ) : ℂ) ∈ Z) (z2 : ((s.sign * M : ℝ) : ℂ) ∈ Z)
    (iZ : ∀ z ∈ Z, z = ((s.sign * t : ℝ) : ℂ) ∨ z = ((s.sign * M : ℝ) : ℂ) ∨ 0 < z.im) : ∃ z ∈ Z, z ∈ G := by
  set τ : ℂ → ℂ := fun z => z - ((s.sign * R : ℝ) : ℂ) with hτ
  have cτ : Continuous τ := continuous_id.sub continuous_const
  have τi : ∀ z, (τ z).im = z.im := fun z => by simp [hτ]
  have imG : ∀ z ∈ G, 0 ≤ z.im := fun z hz => by
    rcases iG z hz with rfl | rfl | h
    exacts [(ofReal_im _).ge, (ofReal_im _).ge, h.le]
  have imZ : ∀ z ∈ Z, 0 ≤ z.im := fun z hz => by
    rcases iZ z hz with rfl | rfl | h
    exacts [(ofReal_im _).ge, (ofReal_im _).ge, h.le]
  have mm : ∃ x y : ℝ, (x : ℂ) ∈ τ '' Z ∧ (y : ℂ) ∈ τ '' Z ∧ x < 0 ∧ 0 < y := by
    have e1 : (((s.sign * t - s.sign * R : ℝ)) : ℂ) ∈ τ '' Z := ⟨_, z1, by simp [hτ]⟩
    have e2 : (((s.sign * M - s.sign * R : ℝ)) : ℂ) ∈ τ '' Z := ⟨_, z2, by simp [hτ]⟩
    rcases sgn s with k | k
    · exact ⟨_, _, e1, e2, by rw [k]; linarith, by rw [k]; linarith⟩
    · exact ⟨_, _, e2, e1, by rw [k]; linarith, by rw [k]; linarith⟩
  obtain ⟨x, y, hx, hy, hx0, hy0⟩ := mm
  have eR : s.opp.sign * (R - r) = s.sign * r - s.sign * R := by rw [opp_sgn]; ring
  have mG : realPt (s.opp.sign * (R - r)) ∈ pt '' (τ '' G) := ⟨_, ⟨_, g1, rfl⟩, by rw [eR]; simp [hτ, realPt]⟩
  have mR : realPt (s.opp.sign * (R - r)) ∈ rayTo s.opp (R - r) := Or.inr ⟨_, mem_Ici.2 le_rfl, rfl⟩
  have cG' : IsCompact (τ '' G) := hG.image cτ
  obtain ⟨_, ⟨z, hz, rfl⟩, hzT⟩ := N11_4Avg.cross (hZ.image cτ) (cZ.image _ cτ.continuousOn) (by rintro _ ⟨z, hz, rfl⟩; rw [τi]; exact imZ z hz) hx hy hx0 hy0
    (T := pt '' (τ '' G) ∪ rayTo s.opp (R - r)) ((cG'.image OnePoint.continuous_coe).isClosed.union (ray_closed _ _))
    (((cG.image _ cτ.continuousOn).image _ OnePoint.continuous_coe.continuousOn).union _ mG mR (ray_conn _ _)) (Or.inr (Or.inl rfl))
    (Or.inl ⟨0, ⟨_, g2, by simp [hτ]⟩, rfl⟩) (by
      rintro p (⟨_, ⟨w, hw, rfl⟩, rfl⟩ | (rfl | ⟨r, -, rfl⟩))
      · exact StrongMarkov.pt_mem_closure_half' (by rw [τi]; exact imG w hw)
      · exact N17_2Chart.pole_mem
      · exact StrongMarkov.pt_mem_closure_half' (by simp))
  refine ⟨z, hz, ?_⟩
  rcases hzT with ⟨_, ⟨w, hw, rfl⟩, e⟩ | h | ⟨a, ha, e⟩
  · have : τ w = τ z := OnePoint.coe_injective e
    rwa [← show w = z from sub_left_injective this]
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exfalso
    have e : ((s.opp.sign * a : ℝ) : ℂ) = τ z := OnePoint.coe_injective e
    have ha : R - r ≤ a := ha
    rcases iZ z hz with h | h | h
    · have e' : ((s.opp.sign * a : ℝ) : ℂ) = ((s.sign * t - s.sign * R : ℝ) : ℂ) := by rw [e, h]; simp [hτ]
      have e' := ofReal_injective e'
      rw [opp_sgn] at e'
      rcases sgn s with k | k <;> rw [k] at e' <;> linarith
    · have e' : ((s.opp.sign * a : ℝ) : ℂ) = ((s.sign * M - s.sign * R : ℝ) : ℂ) := by rw [e, h]; simp [hτ]
      have e' := ofReal_injective e'
      rw [opp_sgn] at e'
      rcases sgn s with k | k <;> rw [k] at e' <;> linarith
    · rw [← τi, ← e, ofReal_im] at h
      exact lt_irrefl _ h

/-- The cut along the gates. -/
def cut (P : Fin 2 → ℂ → Sph) : Set Sph := ⋃ j, P j '' transverse
/-- The part of `V` off the gates. -/
def Wp (V : Set Sph) (P : Fin 2 → ℂ → Sph) : Set Sph := connectedComponentIn (V \ cut P) (P 0 ⟨-2, 1/2⟩)
/-- The part of `V` off the gates and the hull. -/
def Up (V : Set Sph) (P : Fin 2 → ℂ → Sph) (H : Set Sph) : Set Sph := connectedComponentIn (V \ (cut P ∪ H)) (P 0 ⟨-2, 1/2⟩)

/-- One chart with its two gates. -/
structure Ch (f : SphereMap) (V : Region) (P g : Fin 2 → ℂ → Sph) (H C : Set Sph) (e : Sph) : Prop where
  ext : Extended f half V
  sub : V ⊆ half
  cont : ∀ i, ContinuousOn (g i) withRails
  inj : ∀ i, InjOn (g i) withRails
  maps : ∀ i, MapsTo (g i) rect half
  rails : ∀ i, ∀ z ∈ withRails \ rect, ∃ y : ℝ, y ≠ 0 ∧ g i z = realPt y
  eq : ∀ i, ∀ z ∈ withRails, f (g i z) = P i z
  injP : ∀ i, InjOn (P i) withRails
  disj : Disjoint (P 0 '' withRails) (P 1 '' withRails)
  clH : IsClosed H
  offH : ∀ i, Disjoint (P i '' withRails) H
  sides : ∀ i, ∀ w ∈ rect, P i w ∈ Wp V P ↔ w.re < 0
  pol : f pole = e
  eH : e ∈ H
  far : ∀ᶠ w in 𝓝[half] pole, f w ∈ Wp V P
  near : ∀ᶠ w in 𝓝[half] (pt 0), f w ∈ Up V P H
  tip : f (pt 0) ∈ C
  uniq : ∀ w ∈ closure half, f w = f (pt 0) → w = pt 0

namespace Ch
variable {f : SphereMap} {V : Region} {P g : Fin 2 → ℂ → Sph} {H C : Set Sph} {e : Sph} (h : Ch f V P g H C e)
include h

theorem gr (i : Fin 2) : ∀ z ∈ withRails \ rect, ∃ y : ℝ, g i z = realPt y := fun z hz => (h.rails i z hz).imp fun _ k => k.2

theorem g_cl {i : Fin 2} {w : ℂ} (hw : w ∈ withRails) : g i w ∈ closure half := by
  by_cases k : w ∈ rect
  · exact subset_closure (h.maps i k)
  · obtain ⟨y, e⟩ := h.gr i w ⟨hw, k⟩; rw [e]; exact real_cl y

theorem P_rect {i : Fin 2} {w : ℂ} (hw : w ∈ rect) : P i w ∈ V := by
  rw [← h.eq i w (rect_sub hw)]; exact h.ext.1.2.2.1.mapsTo (h.maps i hw)

theorem f_off {q : Sph} (hq : q ∈ closure half) (hn : q ∉ half) : f q ∉ V := N77_3Fin.Sup.ext_out h.ext hq hn

theorem P_rail {i : Fin 2} {w : ℂ} (hw : w ∈ withRails \ rect) : P i w ∉ V := by
  obtain ⟨y, e⟩ := h.gr i w hw
  rw [← h.eq i w hw.1, e]; exact h.f_off (real_cl y) (real_off y)

theorem cut_closed : IsClosed (cut P) := by
  refine isClosed_iUnion_of_finite fun i => ?_
  have h1 : P i '' transverse = f '' (g i '' transverse) := by
    rw [image_image]; exact image_congr fun z hz => (h.eq i z (trans_sub hz)).symm
  rw [h1]
  refine ((isCompact_transverse.image_of_continuousOn ((h.cont i).mono trans_sub)).image_of_continuousOn (h.ext.2.mono ?_)).isClosed
  rintro _ ⟨z, hz, rfl⟩; exact h.g_cl (trans_sub hz)

theorem same {i j : Fin 2} {z w : ℂ} (hz : z ∈ withRails) (hw : w ∈ withRails) (e : P i z = P j w) : i = j ∧ z = w := by
  have hij : i = j := by
    by_contra k
    have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact disjoint_left.1 h.disj ⟨z, hz, rfl⟩ ⟨w, hw, e.symm⟩
    · exact disjoint_left.1 h.disj ⟨w, hw, rfl⟩ ⟨z, hz, e⟩
  subst hij
  exact ⟨rfl, h.injP i hz hw e⟩

theorem off_cut {i : Fin 2} {z : ℂ} (hz : z ∈ withRails) (h0 : z.re ≠ 0) : P i z ∉ cut P := fun k => by
  obtain ⟨j, w, hw, e⟩ := mem_iUnion.1 k
  exact h0 ((h.same (trans_sub hw) hz e).2 ▸ hw.2)

theorem off_lift {i : Fin 2} {z : ℂ} (hz : z ∈ withRails) (h0 : z.re ≠ 0) (j : Fin 2) : g i z ∉ g j '' transverse := by
  rintro ⟨w, hw, e⟩
  have : P j w = P i z := by rw [← h.eq j w (trans_sub hw), e, h.eq i z hz]
  exact h0 ((h.same (trans_sub hw) hz this).2 ▸ hw.2)

omit h in
theorem up_wp : Up V P H ⊆ Wp V P :=
  connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)

omit h in
theorem up_sub : Up V P H ⊆ V \ (cut P ∪ H) := connectedComponentIn_subset _ _

theorem up_open : IsOpen (Up V P H) := (h.ext.1.2.1.1.sdiff (h.cut_closed.union h.clH)).connectedComponentIn

theorem lo_sub' (i : Fin 2) : P i '' Lo ⊆ V \ (cut P ∪ H) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨h.P_rect hz.1, fun k => k.elim (h.off_cut (rect_sub hz.1) hz.2.ne) fun k => ?_⟩
  exact disjoint_left.1 (h.offH i) ⟨z, rect_sub hz.1, rfl⟩ k

theorem P_cont (i : Fin 2) : ContinuousOn (P i) withRails :=
  (h.ext.2.comp (h.cont i) fun z hz => h.g_cl hz).congr fun z hz => (h.eq i z hz).symm

/-- If a half of a gate meets the visible part, it lies in it. -/
theorem lo_up {i : Fin 2} {z : ℂ} (hz : z ∈ Lo) (k : P i z ∈ Up V P H) : P i '' Lo ⊆ Up V P H := by
  unfold Up at k ⊢
  rw [connectedComponentIn_eq k]
  exact (lo_conn.image _ ((h.P_cont i).mono fun z hz => rect_sub hz.1)).subset_connectedComponentIn ⟨z, hz, rfl⟩ (h.lo_sub' i)

theorem base_up : P 0 '' Lo ⊆ Up V P H :=
  h.lo_up mid_lo (mem_connectedComponentIn (h.lo_sub' 0 ⟨_, mid_lo, rfl⟩))

/-- A visible point off the lifted gates and the hull has a germ in the visible part. -/
theorem vis {q : Sph} (hq : q ∈ closure (half ∩ f ⁻¹' Up V P H)) (hg : ∀ j, q ∉ g j '' transverse) (hH : f q ∉ H) :
    ∀ᶠ z in 𝓝[half] q, f z ∈ Up V P H := by
  have cl : IsClosed ((⋃ j, g j '' transverse) ∪ closure half ∩ f ⁻¹' H) :=
    (isClosed_iUnion_of_finite fun j => arc_closed (h.cont j)).union (h.ext.2.preimage_isClosed_of_isClosed isClosed_closure h.clH)
  refine germ (h.ext.2.mono subset_closure) cl (fun k => k.elim (fun k => ?_) fun k => hH k.2) (fun z hz k => ⟨h.ext.1.2.2.1.mapsTo hz, fun k' => ?_⟩) hq
  · obtain ⟨j, hj⟩ := mem_iUnion.1 k; exact hg j hj
  · rcases k' with k' | k'
    · obtain ⟨j, w, hw, e'⟩ := mem_iUnion.1 k'
      by_cases hr : w ∈ rect
      · refine k (Or.inl (mem_iUnion.2 ⟨j, w, hw, h.ext.1.2.2.1.injOn (h.maps j hr) hz ?_⟩))
        rw [h.eq j w (trans_sub hw)]; exact e'
      · exact h.P_rail ⟨trans_sub hw, hr⟩ (by rw [e']; exact h.ext.1.2.2.1.mapsTo hz)
    · exact k (Or.inr ⟨subset_closure hz, k'⟩)

omit h in
theorem lo_dense {z : ℂ} (hz : z ∈ withRails) (h0 : z.re ≤ 0) : z ∈ closure Lo := by
  have h1 : Tendsto (fun t : ℝ => (1 - t : ℝ) • z + t • (⟨-2, 1/2⟩ : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => (1 - t : ℝ) • z + t • (⟨-2, 1/2⟩ : ℂ) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have a1 := abs_lt.1 hz.1
  have a2 := hz.2.1
  have a3 := hz.2.2
  have t0 := ht.1
  have t1 : 0 < 1 - t := by linarith [ht.2]
  refine ⟨⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp <;> nlinarith

/-- The points of a gate on the side `re ≤ 0` are visible, if its half is. -/
theorem vis_lo {i : Fin 2} (hU : P i '' Lo ⊆ Up V P H) {z : ℂ} (hz : z ∈ withRails) (h0 : z.re ≤ 0) : g i z ∈ closure (half ∩ f ⁻¹' Up V P H) := by
  have h1 : g i z ∈ closure (g i '' Lo) := by
    have hm : z ∈ closure (Lo ∩ withRails) := by rw [inter_eq_left.2 (lo_sub.trans rect_sub)]; exact lo_dense hz h0
    have := ((h.cont i) z hz).mono (lo_sub.trans rect_sub) |>.mem_closure_image (lo_dense hz h0)
    exact this
  refine closure_mono ?_ h1
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨h.maps i hw.1, by rw [mem_preimage, h.eq i w (rect_sub hw.1)]; exact hU ⟨w, hw, rfl⟩⟩

theorem f_vis {q : Sph} (hq : q ∈ closure (half ∩ f ⁻¹' Up V P H)) : f q ∈ closure (Up V P H) :=
  closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) ((h.ext.2.mono (closure_mono inter_subset_left)).image_closure ⟨q, hq, rfl⟩)

/-- A rail stays on one side of `0`. -/
theorem rail_sgn {i : Fin 2} {z z' : ℂ} (hz : z ∈ withRails \ rect) (hz' : z' ∈ withRails) (hi : z.im = z'.im) {y y' : ℝ}
    (e₁ : g i z = realPt y) (e₂ : g i z' = realPt y') : 0 < y * y' := by
  set c : ℝ → ℂ := fun t => ⟨t, z.im⟩ with hc
  have cm : ∀ t ∈ Ioo (-4 : ℝ) 4, c t ∈ withRails \ rect := fun t ht =>
    ⟨⟨abs_lt.2 ⟨ht.1, ht.2⟩, hz.1.2⟩, fun k => hz.2 ⟨hz.1.1, k.2⟩⟩
  have cc : Continuous c := by
    have : c = fun t : ℝ => (t : ℂ) + (z.im : ℂ) * I := by funext t; apply Complex.ext <;> simp [hc]
    rw [this]; exact Complex.continuous_ofReal.add continuous_const
  set φ : ℝ → ℝ := fun t => (value (g i (c t))).re with hφ
  have hp : pole ∉ {p : Sph | p ≠ pole} := fun k => k rfl
  have φc : ContinuousOn φ (Ioo (-4) 4) := continuous_re.comp_continuousOn
    ((N10_8Fin.Wc.value_cont hp).comp ((h.cont i).comp cc.continuousOn fun t ht => (cm t ht).1) fun t ht => by
      obtain ⟨y, k⟩ := h.gr i _ (cm t ht)
      show g i (c t) ≠ pole
      rw [k]; exact OnePoint.coe_ne_infty _)
  have φ0 : ∀ t ∈ Ioo (-4 : ℝ) 4, φ t ≠ 0 := fun t ht k => by
    obtain ⟨y, k0, k1⟩ := h.rails i _ (cm t ht)
    refine k0 ?_
    have : φ t = y := by show (value (g i (c t))).re = y; rw [k1]; rfl
    rw [← this]; exact k
  have t1 : z.re ∈ Ioo (-4 : ℝ) 4 := abs_lt.1 hz.1.1
  have t2 : z'.re ∈ Ioo (-4 : ℝ) 4 := abs_lt.1 hz'.1
  have v1 : φ z.re = y := by show (value (g i ⟨z.re, z.im⟩)).re = y; rw [show (⟨z.re, z.im⟩ : ℂ) = z from rfl, e₁]; rfl
  have v2 : φ z'.re = y' := by show (value (g i ⟨z'.re, z.im⟩)).re = y'; rw [hi, show (⟨z'.re, z'.im⟩ : ℂ) = z' from rfl, e₂]; rfl
  have n1 : y ≠ 0 := v1 ▸ φ0 _ t1
  have n2 : y' ≠ 0 := v2 ▸ φ0 _ t2
  by_contra k
  have oc := (isPreconnected_Ioo.image φ φc).ordConnected
  have m1 : y ∈ φ '' Ioo (-4) 4 := ⟨_, t1, v1⟩
  have m2 : y' ∈ φ '' Ioo (-4) 4 := ⟨_, t2, v2⟩
  have : (0 : ℝ) ∈ φ '' Ioo (-4) 4 := by
    rcases lt_or_gt_of_ne n1 with a | a <;> rcases lt_or_gt_of_ne n2 with b | b
    · exact absurd (mul_pos_of_neg_of_neg a b) k
    · exact oc.out m1 m2 ⟨a.le, b.le⟩
    · exact oc.out m2 m1 ⟨b.le, a.le⟩
    · exact absurd (mul_pos a b) k
  obtain ⟨t, ht, k⟩ := this
  exact φ0 t ht k

end Ch

end IGBlueprint.Lib.N11_4Tgd
