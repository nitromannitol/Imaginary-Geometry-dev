import IGBlueprint.Lib.N25_6LandRigB

/-!
# Node 25.6, landing: the clock between the ray and the chord in one cap

`Tail`: the tips of a ray in the opening, at growing windows. `Rig.clock`: the ray exits the caps. `Rig.phi`: if the ray up to
this exit is the segment of a chord, there is an increasing change of time between them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N25_6Land

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg
open IGBlueprint.Lib.N24_3Fin hiding back

local notation "I" => unitInterval

/-- The tips of a ray in the prelanding windows. -/
structure Tail (o : Opening) (N : ℕ → Nest) (r : ℕ → Radial) (b : ℕ → ℝ≥0) : Prop where
  pos : ∀ n, 0 < b n
  cont : ∀ n, ContinuousOn (r n).tip (Icc 0 (b n))
  disc : ∀ n, ∀ t ≤ b n, ‖(r n).tip t‖ ≤ 1
  zero : ∀ n, (r n).tip 0 = cis o.a.w
  move : ∀ n, ∀ u w, u < w → w ≤ b n → ∃ v ∈ Icc u w, (r n).tip v ≠ (r n).tip u
  agree : ∀ n m t, t ≤ b n → t ≤ b m → (r n).tip t = (r m).tip t
  leave : ∀ n, (r n).tip (b n) ∉ o.f '' closure (points (N n).outer.inside)

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {G₂ k₂ : ℂ → ℂ} {δ₂ d : ℝ}

theorem Rig.region (R : Rig K o G k₀ δ G₂ k₂ δ₂ d) (n : ℕ) :
    CapRegion (hat (G ∘ G₂) (k₀ ∘ k₂) ((-(d / 4) : ℝ) : ℂ)).re (hat (G ∘ G₂) (k₀ ∘ k₂) ((d / 4 : ℝ) : ℂ)).re
      (hat (G ∘ G₂) (k₀ ∘ k₂) ∘ karc (n + 1) (d / 4)) ((G ∘ G₂) '' kcap (n + 1) (d / 4)) :=
  (R.C.chart.comp R.h₂ R.hm).icap_region (by positivity) (by linarith [R.d0]) (by linarith [R.d0, R.dδ])

theorem Rig.region_closure (R : Rig K o G k₀ δ G₂ k₂ δ₂ d) (n : ℕ) {z : ℂ}
    (hz : z ∈ closure ((G ∘ G₂) '' kcap (n + 1) (d / 4))) :
    ∃ v ∈ closure (kcap (n + 1) (d / 4)), v ∈ S0 δ₂ ∧ hat G₂ k₂ v ∈ S0 δ ∧ z = hat G k₀ (hat G₂ k₂ v) := by
  have hd := R.d0
  have hr := kcap_region (h := (n : ℝ) + 1) (d := d / 4) (by positivity) (by linarith)
  rw [(R.C.chart.comp R.h₂ R.hm).closure_image hr (by linarith [R.dδ]) (by linarith [R.dδ])] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  have hv' : v ∈ S0 δ₂ := R.h₂.dom' hr (by linarith [R.dδ]) (by linarith [R.dδ]) hv
  exact ⟨v, hv, hv', R.C.chart.hat_mem R.h₂ R.hm hv', R.C.chart.hat_comp R.h₂ R.hm hv'⟩

theorem Rig.region_outer (R : Rig K o G k₀ δ G₂ k₂ δ₂ d) (n : ℕ) :
    closure ((G ∘ G₂) '' kcap (n + 1) (d / 4)) ⊆ closure (points (nst G k₀ G₂ k₂ d n).outer.inside) := by
  intro z hz
  obtain ⟨v, hv, -, -, rfl⟩ := R.region_closure n hz
  have h1 := R.outer_mem n (R.kcap_sub n hv)
  have hd := R.d0
  have hri := (R.C.chart.comp R.h₂ R.hm).icap_region (a := (n : ℝ) + 1 + 2) (d := d / 2) (by positivity)
    (by linarith) (by linarith [R.dδ])
  have h2 : onSphere (nst G k₀ G₂ k₂ d n).outer.inside = pt '' ((G ∘ G₂) '' kcap ((n : ℝ) + 1 + 2) (d / 2)) :=
    hri.onS
  have h3 : points (nst G k₀ G₂ k₂ d n).outer.inside = (G ∘ G₂) '' kcap ((n : ℝ) + 1 + 2) (d / 2) :=
    points_win hri.op
  rw [h2, hri.closure_pt] at h1
  obtain ⟨p, hp, he⟩ := h1
  rw [h3, ← OnePoint.coe_injective he]; exact hp

variable {r : ℕ → Radial} {b : ℕ → ℝ≥0}

/-- **The clock of a cap.** -/
theorem Rig.clock (R : Rig K o G k₀ δ G₂ k₂ δ₂ d) (P : Tail o (nst G k₀ G₂ k₂ d) r b) (n : ℕ) :
    0 < o.exitClock (nst G k₀ G₂ k₂ d n) (r n) ∧ o.exitClock (nst G k₀ G₂ k₂ d n) (r n) < b n ∧
      ∀ t ≤ o.exitClock (nst G k₀ G₂ k₂ d n) (r n), ∃ v ∈ S0 δ,
        (r n).tip t = o.f (hat G k₀ v) ∧ 0 ≤ (hat G k₀ v).im := by
  have hz := R.C.hz
  have hri := R.region n
  set S := (G ∘ G₂) '' kcap ((n : ℝ) + 1) (d / 4) with hS
  set γ := hat (G ∘ G₂) (k₀ ∘ k₂) ∘ karc ((n : ℝ) + 1) (d / 4) with hγ
  have him : ∀ z ∈ closure S, 0 ≤ z.im := fun z hz' => by
    have h1 : closure S ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun w hw => le_of_lt (show 0 < w.im from hri.up hw))
        (isClosed_le continuous_const Complex.continuous_im)
    exact h1 hz'
  have hfc : ContinuousOn o.f (closure S) := (continuousOn_f hz).mono him
  obtain ⟨W, hW, hW1, hW2⟩ := hri.rel_open
  set p : ℝ → ℂ := fun t => (r n).tip t.toNNReal with hp
  have hpos := P.pos n
  have hb : (0 : ℝ) < b n := NNReal.coe_pos.2 hpos
  have hpc : ContinuousOn p (Icc 0 (b n : ℝ)) := (P.cont n).comp continuous_real_toNNReal.continuousOn
    fun t ht => ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 ht.2⟩
  have hcl : closure S \ γ '' I ∪ γ '' I = closure S := sdiff_union_of_subset hri.arc_sub
  have hopen : IsOpen {v : ℂ | v ≠ o.poleImage ∧ o.inv v ∈ W} := by
    have h1 : ContinuousOn o.inv {v : ℂ | v ≠ o.poleImage} := fun v hv =>
      (continuousAt_inv hv).continuousWithinAt
    exact h1.isOpen_inter_preimage isOpen_ne hW
  obtain ⟨F, hF, hFE, hFb⟩ := leave (O := o.f '' (closure S \ γ '' I)) (E := o.f '' (γ '' I)) hb hpc
    (by rw [← image_union, hcl]
        exact (hri.cpt.image_of_continuousOn hfc).isClosed) hopen
    (fun t ht h1 => by
      have hd := P.disc n t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht.2)
      exact ⟨_, hW2 _ h1.2 (im_inv_nonneg hz hd h1.1), f_inv hz h1.1⟩)
    (by
      rintro _ ⟨z, hz', rfl⟩
      exact ⟨f_ne_pole hz (him z hz'.1), by
        show o.inv (o.f z) ∈ W
        rw [inv_f hz (him z hz'.1)]; exact hW1 hz'⟩)
    ⟨0, hri.zero_mem, by
      show o.f 0 = (r n).tip (0 : ℝ).toNNReal
      rw [Real.toNNReal_zero, P.zero n, f_zero hz]⟩
    (by
      rw [← image_union, hcl]
      show (r n).tip (b n : ℝ).toNNReal ∉ _
      rw [Real.toNNReal_coe]
      exact fun h1 => P.leave n (image_mono (R.region_outer n) h1))
  have htr : (nst G k₀ G₂ k₂ d n).inner.edge.trace = pt '' (γ '' I) := edge_trace hri.arc.cont
  have hclk : o.exitClock (nst G k₀ G₂ k₂ d n) (r n) = F.toNNReal := by
    refine le_antisymm (csInf_le' ?_) (le_csInf ⟨F.toNNReal, ?_⟩ fun t ht => ?_)
    · obtain ⟨z, hz', he⟩ := hFE
      show pt (o.inv ((r n).tip F.toNNReal)) ∈ (nst G k₀ G₂ k₂ d n).inner.edge.trace
      rw [show (r n).tip F.toNNReal = o.f z from he.symm, inv_f hz (him z (hri.arc_sub hz')), htr]
      exact ⟨z, hz', rfl⟩
    · obtain ⟨z, hz', he⟩ := hFE
      show pt (o.inv ((r n).tip F.toNNReal)) ∈ (nst G k₀ G₂ k₂ d n).inner.edge.trace
      rw [show (r n).tip F.toNNReal = o.f z from he.symm, inv_f hz (him z (hri.arc_sub hz')), htr]
      exact ⟨z, hz', rfl⟩
    · by_contra hlt
      have hlt : t < F.toNNReal := not_le.1 hlt
      have h1 : (t : ℝ) < F := by
        have := NNReal.coe_lt_coe.2 hlt
        rwa [Real.coe_toNNReal _ hF.1.le] at this
      obtain ⟨z, hz', he⟩ := hFb t ⟨t.coe_nonneg, h1⟩
      have he : o.f z = (r n).tip t := by rw [he]; show (r n).tip (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
      change pt (o.inv ((r n).tip t)) ∈ (nst G k₀ G₂ k₂ d n).inner.edge.trace at ht
      rw [← he, inv_f hz (him z hz'.1), htr] at ht
      obtain ⟨y, hy, hy'⟩ := ht
      rw [OnePoint.coe_injective hy'] at hy
      exact hz'.2 hy
  rw [hclk]
  refine ⟨Real.toNNReal_pos.2 hF.1, ?_, fun t ht => ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hF.1.le]; exact hF.2
  · have h1 : (t : ℝ) ≤ F := by
      have := NNReal.coe_le_coe.2 ht
      rwa [Real.coe_toNNReal _ hF.1.le] at this
    have h2 : ∃ z ∈ closure S, (r n).tip t = o.f z := by
      rcases eq_or_lt_of_le h1 with h3 | h3
      · obtain ⟨z, hz', he⟩ := hFE
        exact ⟨z, hri.arc_sub hz', by rw [he, ← h3]; show _ = (r n).tip (t : ℝ).toNNReal; rw [Real.toNNReal_coe]⟩
      · obtain ⟨z, hz', he⟩ := hFb t ⟨t.coe_nonneg, h3⟩
        exact ⟨z, hz'.1, by rw [he]; show _ = (r n).tip (t : ℝ).toNNReal; rw [Real.toNNReal_coe]⟩
    obtain ⟨z, hz', he⟩ := h2
    obtain ⟨v, -, -, hv, rfl⟩ := R.region_closure n hz'
    exact ⟨_, hv, he, him _ hz'⟩

variable {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

/-- **The clock between the ray and the chord in one cap.** -/
theorem Rig.phi (R : Rig K o G k₀ δ G₂ k₂ δ₂ d) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {w : Word}
    (hw : w.ready) (P : Tail o (nst G k₀ G₂ k₂ d) r b) {c : Curve} (hs : c.Simple)
    (h0 : c.start = pt 0) {bc : ℝ} (hb : bc ∈ Ioc 0 1)
    (hall : ∀ t ∈ Icc 0 bc, ∃ z : ℂ, 0 ≤ z.im ∧ c.run t = pt z) (n : ℕ)
    (hend : value (c.run bc) ∉ closure (G₂ '' kcap ((n : ℝ) + 1) (d / 4)))
    (hedge : o.toEdge (nst G k₀ G₂ k₂ d n) (r n) = (lch w G k₀ δ ℓ₃).segment (nst G k₀ G₂ k₂ d n) c) :
    ∃ F ∈ Ioo 0 bc, value (c.run F) ∈ (hat G₂ k₂ ∘ karc (n + 1) (d / 4)) '' I ∧
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 (o.exitClock (nst G k₀ G₂ k₂ d n) (r n) : ℝ)) ∧
      StrictMonoOn φ (Icc 0 (o.exitClock (nst G k₀ G₂ k₂ d n) (r n) : ℝ)) ∧ φ 0 = 0 ∧
      φ (o.exitClock (nst G k₀ G₂ k₂ d n) (r n)) = F ∧
      ∀ t ∈ Icc (0 : ℝ) (o.exitClock (nst G k₀ G₂ k₂ d n) (r n)), value (c.run (φ t)) ∈ S0 δ ∧
        (r n).tip t.toNNReal = o.f (hat G k₀ (value (c.run (φ t)))) := by
  have hz := R.C.hz
  set T : ℕ → ℝ≥0 := fun n => o.exitClock (nst G k₀ G₂ k₂ d n) (r n) with hT
  set cc : ℝ → ℂ := fun t => value (c.run t) with hcc
  obtain ⟨F, hF, hFE, hFin, p, hpi, hpseg, hpval⟩ := R.seg_raw L hw n hs h0 hb hall hend
  obtain ⟨hT0, hTb, hTv⟩ := R.clock P n
  have hT0' : (0 : ℝ) < T n := NNReal.coe_pos.2 hT0
  have hmem : ∀ u : I, ((T n : ℝ) * u).toNNReal ≤ T n := fun u => by
    rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right hT0'.le u.2.2
  have hne : ∀ t ≤ T n, (r n).tip t ≠ o.poleImage := fun t ht => by
    obtain ⟨v, -, he, him⟩ := hTv t ht
    rw [he]; exact f_ne_pole hz him
  have hfc : Continuous fun u : I => pt (o.inv ((r n).tip ((T n : ℝ) * u).toNNReal)) := by
    refine (OnePoint.continuous_coe (X := ℂ)).comp (continuous_iff_continuousAt.2 fun u => ?_)
    have h1 : Continuous fun u : I => (r n).tip ((T n : ℝ) * u).toNNReal :=
      (P.cont n).comp_continuous (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val))
        fun u => ⟨zero_le, (hmem u).trans hTb.le⟩
    exact ContinuousAt.comp (g := o.inv) (f := fun u : I => (r n).tip ((T n : ℝ) * u).toNNReal)
      (continuousAt_inv (hne _ (hmem u))) h1.continuousAt
  set f : RawCurve := ⟨_, hfc⟩ with hf
  have hfe : Curve.ofRaw f = Curve.ofRaw (p) := by
    rw [← hpseg, ← hedge]
    exact (N17_2Chart.ofFun_eq fun u => rfl).symm
  have hinvi : ∀ t ≤ T n, ∀ t' ≤ T n, o.inv ((r n).tip t) = o.inv ((r n).tip t') →
      (r n).tip t = (r n).tip t' := fun t ht t' ht' he => by
    rw [← f_inv hz (hne t ht), ← f_inv hz (hne t' ht'), he]
  obtain ⟨φ, hφc, hφm, hφ0, hφ1, hφ⟩ := match_curves hpi (p := f) (fun u u' huu' => by
    have h1 : ((T n : ℝ) * u).toNNReal < ((T n : ℝ) * u').toNNReal := by
      rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (mul_nonneg hT0'.le u.2.1)]
      exact mul_lt_mul_of_pos_left huu' hT0'
    obtain ⟨v, hv, hv'⟩ := P.move n _ _ h1 ((hmem u').trans hTb.le)
    have hvr : (T n : ℝ) * u ≤ v ∧ (v : ℝ) ≤ T n * u' :=
      ⟨Real.toNNReal_le_iff_le_coe.1 hv.1,
        (Real.le_toNNReal_iff_coe_le (mul_nonneg hT0'.le u'.2.1)).1 hv.2⟩
    have h2 : (v : ℝ) / T n ∈ I := ⟨by positivity, (div_le_one hT0').2
      (hvr.2.trans (mul_le_of_le_one_right hT0'.le u'.2.2))⟩
    refine ⟨⟨_, h2⟩, ⟨?_, ?_⟩, fun he => hv' ?_⟩
    · show (u : ℝ) ≤ v / T n
      rw [le_div_iff₀ hT0']; linarith [hvr.1]
    · show (v : ℝ) / T n ≤ u'
      rw [div_le_iff₀ hT0']; linarith [hvr.2]
    · have h3 : ((T n : ℝ) * (v / T n)).toNNReal = v := by
        rw [mul_div_cancel₀ _ hT0'.ne', Real.toNNReal_coe]
      have h4 : o.inv ((r n).tip ((T n : ℝ) * (v / T n)).toNNReal) =
        o.inv ((r n).tip ((T n : ℝ) * u).toNNReal) := OnePoint.coe_injective he
      rw [h3] at h4
      exact hinvi _ (hv.2.trans (hmem u')) _ (hmem u) h4) hfe
  set ψ : ℝ → ℝ := fun t => F * (φ (projIcc 0 1 zero_le_one (t / T n)) : ℝ) with hψ
  have hpr : ∀ t ∈ Icc (0 : ℝ) (T n), (projIcc 0 1 zero_le_one (t / T n) : ℝ) = t / T n := fun t ht => by
    rw [projIcc_of_mem zero_le_one ⟨div_nonneg ht.1 hT0'.le, (div_le_one hT0').2 ht.2⟩]
  refine ⟨F, hF, hFE, ψ, ?_, ?_, ?_, ?_, fun t ht => ?_⟩
  · exact (continuous_const.mul (continuous_subtype_val.comp (hφc.comp
      (continuous_projIcc.comp (continuous_id.div_const _))))).continuousOn
  · intro t ht t' ht' htt'
    refine mul_lt_mul_of_pos_left (hφm ?_) hF.1
    show (projIcc 0 1 zero_le_one (t / T n) : ℝ) < projIcc 0 1 zero_le_one (t' / T n)
    rw [hpr t ht, hpr t' ht']
    exact div_lt_div_of_pos_right htt' hT0'
  · show F * (φ (projIcc 0 1 zero_le_one (0 / T n)) : ℝ) = 0
    rw [zero_div, projIcc_left]
    show F * (φ 0 : ℝ) = 0
    rw [hφ0]; simp
  · show F * (φ (projIcc 0 1 zero_le_one (T n / T n)) : ℝ) = F
    rw [div_self hT0'.ne', projIcc_right]
    show F * (φ 1 : ℝ) = F
    rw [hφ1]; simp
  · set u := projIcc 0 1 zero_le_one (t / T n) with hu
    have hut : (T n : ℝ) * u = t := by rw [hpr t ht, mul_div_cancel₀ _ hT0'.ne']
    have h1 : p (φ u) = pt (o.inv ((r n).tip ((T n : ℝ) * u).toNNReal)) := hφ u
    rw [hpval, hut] at h1
    have h2 : hat G k₀ (cc (ψ t)) = o.inv ((r n).tip t.toNNReal) := OnePoint.coe_injective h1
    have h3 : ψ t ∈ Icc 0 (F) := ⟨mul_nonneg hF.1.le (φ u).2.1,
      mul_le_of_le_one_right hF.1.le (φ u).2.2⟩
    obtain ⟨v, -, -, hv, he⟩ := hFin _ h3
    refine ⟨by show value (c.run (ψ t)) ∈ _; rw [he]; exact hv, ?_⟩
    rw [h2, f_inv hz (hne _ (Real.toNNReal_le_iff_le_coe.2 ht.2))]

end IGBlueprint.Lib.N25_6Land
