import IGBlueprint.Lib.N53_1FinLatGeo

/-!
# Node 53.1: two launches at one landing go on together

**`lateGo`** (`LateGo`): two caps of one field at one landing of a path differ by a real germ (`half_germ`). The side along the path has the weight `0` in both, so
there is no turn (`val_free`), the weights on the line are equal, and the two samples are rigid.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads cap_pts bv_restrict)
open IGBlueprint.Lib.N63_3Fin (Gm cap_win root_read c_mul)
open IGBlueprint.Lib.N36_2Fin (ang)

variable {G ϑ : ℂ → ℂ} {R r k : ℝ}

/-- **The values at the root**, read through a germ. -/
theorem val_free {s : Side} {β₁ β₂ : ℝ} {g₁ g₂ : HField} {n : ℤ} (hr₁ : ∃ ε > 0, boundaryValue g₁ {y | s.sign * y ∈ Ioo 0 ε} β₁)
    (hr₂ : ∃ ε > 0, boundaryValue g₂ {y | s.sign * y ∈ Ioo 0 ε} β₂) (H : Gm G R) (hϑ : DifferentiableOn ℂ ϑ (ball 0 R)) (hϑr : ∀ x : ℝ, |x| < R → (ϑ x).im = 0)
    (hf : restrictField (hCap R) g₁ = coordField (hCap R) G (fun z => (ϑ z).im + n * fullTurn) (chi k) g₂) : β₁ = β₂ - chi k * (n * fullTurn) := by
  have hz : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hbx : ∀ {r : ℝ} (x : ℝ), (x : ℂ) ∈ ball (0 : ℂ) r ↔ |x| < r := fun x => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hsq : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  obtain ⟨ε₂, hε₂, hb₂⟩ := hr₂
  obtain ⟨ε₁, hε₁, hb₁⟩ := hr₁
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self H.pos
  obtain ⟨δ, hδ, hδ2, hre⟩ : ∃ δ > 0, δ ≤ R ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 < (deriv G z).re := by
    have h1 : ContinuousAt (fun z => (deriv G z).re) 0 := Complex.continuous_re.continuousAt.comp
      ((H.diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds h0R))
    have h2 : 0 < (deriv G 0).re := by have := (H.real 0 (by simpa using H.pos)).2.2; rwa [hz] at this
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (lt_mem_nhds h2))
    exact ⟨min δ R, lt_min hδ H.pos, min_le_right _ _, fun z hz => h3 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hsub := ball_subset_ball (x := (0 : ℂ)) hδ2
  obtain ⟨Ψ, r, ρ, hr, hrδ, hg⟩ := N59_2Fin.exists_germ (G := G) (p := 0) hδ
    ⟨by rw [hz]; exact H.diff.mono hsub, fun x hx => (H.real x (((hbx x).1 (by rwa [hz] at hx)).trans_le hδ2)).1⟩
    (by rw [hz]; exact fun z h => H.low z (hsub h)) (by rwa [hz])
  have hG0' : (G ((0 : ℝ) : ℂ)).re = 0 := by rw [hz, H.zero]; rfl
  rw [hG0'] at hg
  have hρ : 0 < ρ := by
    have := hg.maps (mem_ball_self (x := ((0 : ℝ) : ℂ)) hr)
    exact dist_nonneg.trans_lt (mem_ball.1 this)
  set ε' := min (min ε₂ (ρ / 2)) 1 with hε'
  have hε'0 : 0 < ε' := lt_min (lt_min hε₂ (half_pos hρ)) one_pos
  have hε'ρ : ε' < ρ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  obtain ⟨ε, hε, hεr, hεε, hm⟩ : ∃ ε > 0, ε ≤ r ∧ ε ≤ ε₁ ∧ MapsTo G (ball 0 ε) (ball 0 ε') := by
    have h1 := (H.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0R)).tendsto
    rw [H.zero] at h1
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (ball_mem_nhds 0 hε'0))
    exact ⟨min e (min r ε₁), lt_min he (lt_min hr hε₁), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun z hz => h2 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hε2 : ε ≤ R := hεr.trans (hrδ.trans hδ2)
  have hcp : ∀ e : ℝ, points (hCap e) = ball ((0 : ℝ) : ℂ) e ∩ IGBlueprint.H := fun e => by
    rw [cap_pts, halfDisk, inter_comm, Complex.ofReal_zero]
  have hc2 : hCap ε ≤ hCap R := fun z h => by
    have h1 : z ∈ points (hCap ε) := h
    show z ∈ points (hCap R)
    rw [cap_pts] at h1 ⊢; exact ⟨h1.1, ball_subset_ball hε2 h1.2⟩
  set A : ℂ → ℝ := fun z => (ϑ z).im + n * fullTurn with hA
  have hAc : ContinuousOn A (ball 0 R) :=
    (Complex.continuous_im.comp_continuousOn hϑ.continuousOn).add continuousOn_const
  have hsr : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball (hrδ.trans hδ2)
  have hside : ∀ {e : ℝ}, ∀ y ∈ {y : ℝ | s.sign * (y - 0) ∈ Ioo 0 e}, y ∈ Ioo (0 - e) (0 + e) := fun y hy => by
    have h1 : s.sign * (y - 0) ∈ Ioo 0 _ := hy
    cases s <;> simp only [Side.sign] at h1 <;> constructor <;> linarith [h1.1, h1.2]
  have k2 := N59_2Fin.bv_transport hg hεr hε'ρ (by rwa [hz]) (hcp ε) (hcp ε')
    (β := fun z => -chi k * A z) (β₀ := -chi k * (n * fullTurn))
    (by rw [hz]; exact (hAc.mono hsr).const_mul _)
    (fun x hx => by
      rw [hz] at hx
      simp only [hA, hϑr x ((hbx x).1 (hsr hx)), zero_add]) (s := s)
    (bv_restrict (cap_win ε') (hcp ε') hb₂ (fun y hy => by
      have h1 : s.sign * (y - 0) ∈ Ioo 0 ε' := hy
      rw [sub_zero] at h1
      exact ⟨h1.1, h1.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩) hside)
  have hsε : halfDisk ε ⊆ ball (0 : ℂ) R := fun z h => ball_subset_ball hε2 h.2
  have e1 : pullAdd (hCap ε) G (fun z => -chi k * A z) (restrictField (hCap ε') g₂) = restrictField (hCap ε) g₁ := by
    have h1 := N14_1.coordField_restrict_ambient (V := hCap ε) (M := hCap ε') (cap_win ε') (f := G) (a := A) (chi k)
      (by rw [cap_pts]; exact H.diff.mono hsε) (by rw [cap_pts]; exact H.inj.mono hsε)
      (by rw [cap_pts, cap_pts]; exact fun z h => ⟨H.up ⟨h.1, ball_subset_ball hε2 h.2⟩, hm h.2⟩)
      (by rw [cap_pts]; exact hAc.mono hsε) g₂
    refine Eq.trans h1 ?_
    rw [← N21_2.restrictField_trans hc2 (cap_win R), hf]
    exact (N21_2.restrictField_pullAdd hc2 (by rw [cap_pts]; exact H.diff.mono fun z h => h.2)
      (by rw [cap_pts]; exact H.inj.mono fun z h => h.2)
      (by rw [cap_pts]; exact fun z h => by exact H.up h)
      (by rw [cap_pts]; exact (hAc.mono fun z h => h.2).const_mul _) g₂).symm
  rw [e1] at k2
  have k1 := bv_restrict (cap_win ε) (hcp ε) hb₁ (I := {y | s.sign * (y - 0) ∈ Ioo 0 ε}) (fun y hy => by
    have h1 : s.sign * (y - 0) ∈ Ioo 0 ε := hy
    rw [sub_zero] at h1; exact ⟨h1.1, h1.2.trans_le hεε⟩) hside
  have h1 := N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop))
    ⟨s.sign * (ε / 2), by show s.sign * (s.sign * (ε / 2) - 0) ∈ Ioo 0 ε; rw [sub_zero, ← mul_assoc, hsq, one_mul]; exact ⟨half_pos hε, half_lt_self hε⟩⟩ k1 k2
  linarith

theorem gm_shrink (h : Gm G R) : ∃ e ≤ R, Gm G e ∧ ∀ z ∈ ball (0 : ℂ) e, ‖G z‖ < 2 := by
  have h1 := (h.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h.pos))).tendsto
  rw [h.zero] at h1
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (ball_mem_nhds 0 two_pos))
  exact ⟨min e R, min_le_right _ _, h.mono (lt_min he h.pos) (min_le_right _ _), fun z hz => by simpa using h2 z (ball_subset_ball (min_le_left _ _) hz)⟩

theorem cap_le {e e' : ℝ} (h : e ≤ e') : hCap e ≤ hCap e' := fun z hz => by
  have h1 : z ∈ points (hCap e) := hz
  show z ∈ points (hCap e')
  rw [cap_pts] at h1 ⊢; exact ⟨h1.1, ball_subset_ball h h1.2⟩

/-- **Two fields read from one field in two half disks.** -/
theorem cap_fld {U : Window} {F₁ F₂ : ℂ → ℂ} {A₁ A₂ : ℂ → ℝ} {g₁ g₂ : HField} {h : Fld U} (d₁ : DifferentiableOn ℂ F₁ (halfDisk 2)) (i₁ : InjOn F₁ (halfDisk 2))
    (m₁ : MapsTo F₁ (halfDisk 2) (points U)) (l₁ : Lift (halfDisk 2) F₁ A₁) (d₂ : DifferentiableOn ℂ F₂ (halfDisk 2)) (i₂ : InjOn F₂ (halfDisk 2))
    (m₂ : MapsTo F₂ (halfDisk 2) (points U)) (l₂ : Lift (halfDisk 2) F₂ A₂) (e₁ : restrictField (hCap 2) g₁ = coordField (hCap 2) F₁ A₁ (chi k) h)
    (e₂ : restrictField (hCap 2) g₂ = coordField (hCap 2) F₂ A₂ (chi k) h) (H : Gm G R) (hR : R ≤ 2) (hG : ∀ z ∈ ball (0 : ℂ) R, ‖G z‖ < 2)
    (hF : ∀ z ∈ halfDisk R, F₁ z = F₂ (G z)) (hϑ : DifferentiableOn ℂ ϑ (ball 0 R)) (hϑe : ∀ z ∈ ball (0 : ℂ) R, Complex.exp (ϑ z) = deriv G z) :
    ∃ n : ℤ, restrictField (hCap R) g₁ = coordField (hCap R) G (fun z => (ϑ z).im + n * fullTurn) (chi k) g₂ := by
  have ho : IsOpen (halfDisk R) := hd_open R
  have hb : halfDisk R ⊆ ball (0 : ℂ) R := fun z hz => hz.2
  have hH : halfDisk R ⊆ halfDisk 2 := fun z hz => ⟨hz.1, ball_subset_ball hR hz.2⟩
  have hup : MapsTo G (halfDisk R) (halfDisk 2) := fun z hz => ⟨H.up hz, mem_ball_zero_iff.2 (hG z hz.2)⟩
  have hGd := H.diff.mono hb
  have hdT : ∀ z ∈ halfDisk R, deriv F₁ z = deriv F₂ (G z) * deriv G z := fun z hz => by
    have h1 : F₁ =ᶠ[𝓝 z] F₂ ∘ G := by filter_upwards [ho.mem_nhds hz] with v hv using hF v hv
    rw [h1.deriv_eq]
    exact deriv_comp z (d₂.differentiableAt ((hd_open 2).mem_nhds (hup hz))) (hGd.differentiableAt (ho.mem_nhds hz))
  have hD : ContinuousOn (fun z => A₁ z - ((ϑ z).im + A₂ (G z))) (halfDisk R) :=
    (l₁.1.mono hH).sub ((Complex.continuous_im.comp_continuousOn (hϑ.continuousOn.mono hb)).add (l₂.1.comp hGd.continuousOn hup))
  have hDi : ∀ z ∈ halfDisk R, ∃ j : ℤ, A₁ z - ((ϑ z).im + A₂ (G z)) = j * fullTurn := fun z hz => by
    refine N27_3Fin.argOf_diff (l₁.2 z (hH hz)) ?_
    rw [hdT z hz, ← hϑe z (hb hz), add_comm]
    exact N27_3Fin.argOf_mul (l₂.2 _ (hup hz)) (N49_1Fin.argOf_exp _)
  have hz₀ : ((R / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk R := ⟨by show 0 < (((R / 2 : ℝ) : ℂ) * Complex.I).im; simp [H.pos], by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos H.pos)]; linarith [H.pos]⟩
  obtain ⟨n, hn⟩ := hDi _ hz₀
  refine ⟨n, ?_⟩
  have hc : ∀ z ∈ halfDisk R, A₁ z = (ϑ z).im + A₂ (G z) + n * fullTurn := fun z hz => by
    have h1 := N29_1.connected_turn_constant (N62_8Fin.half_convex R).isPreconnected hD hDi hz hz₀
    rw [hn] at h1; linarith
  have hp : ∀ e : ℝ, points (hCap e) = halfDisk e := cap_pts
  have hϑc : ContinuousOn (fun z => (ϑ z).im + (n : ℝ) * fullTurn) (halfDisk R) :=
    (Complex.continuous_im.comp_continuousOn (hϑ.continuousOn.mono hb)).add continuousOn_const
  rw [← N21_2.restrictField_trans (cap_le hR) (cap_win 2) g₁, e₁, ← N14_1.coordField_restrict_ambient (cap_win 2) (chi k) (by rw [hp]; exact hGd) (by rw [hp]; exact H.inj.mono hb)
    (by rw [hp, hp]; exact hup) (by rw [hp]; exact hϑc) g₂, e₂]
  unfold coordField
  rw [N21_2.restrictField_pullAdd (cap_le hR) (by rwa [hp]) (by rwa [hp]) (by rwa [hp]) (by rw [hp]; exact continuousOn_const.mul l₁.1),
    N4_6FieldCompose.pullAdd_comp (U := U) (V := hCap 2) (W := hCap R) (by rwa [hp]) (by rwa [hp]) (by rwa [hp]) (by rw [hp]; exact continuousOn_const.mul l₂.1)
      (by rw [hp]; exact hGd) (by rw [hp]; exact H.inj.mono hb) (by rw [hp, hp]; exact hup) (by rw [hp]; exact continuousOn_const.mul hϑc)]
  exact N14_1.pullAdd_congrOn (fun z hz => hF z (hp R ▸ hz)) (fun z hz => by rw [hc z (hp R ▸ hz)]; ring) _

theorem one_cum (s : Side) (ρ : ℝ) : (Word.one s 0 ρ).cum s 0 = ρ ∧ (Word.one s 0 ρ).cum s.opp 0 = 0 := by
  constructor
  · cases s <;> · show ∑ i : Fin 1, _ = _
                  simp [Word.one, Side.select, Word.atSide]
  · cases s <;> exact Finset.sum_empty

theorem one_sites (s : Side) (ρ : ℝ) (e : Side) : ∀ y ∈ (Word.one s 0 ρ).sites e, y = 0 := fun y ⟨b, hb⟩ => by
  cases s <;> cases e <;> simp [Word.one, Side.select, Word.atSide] at hb <;> exact hb.1

variable {K : ℝ} {S : Set Sample} {h : HField} {e : Side} {β : ℝ → ℂ} {t : ℝ} {O : Set ℂ} {s : Side} {ρ : ℝ} {X : Stage} {g : HField} {f : ℂ → ℂ} {α : ℂ → ℝ}

theorem Cap.hcap (C : Cap K S h e β t O s ρ X g f α) (hz : (β t).im = 0) : ∃ v ∈ Ico 0 t, InjOn β (Icc v t) ∧ Hcap f s (β '' Icc v t) := by
  obtain ⟨v, hv, hi, h1, h2⟩ := C.old
  exact ⟨v, hv, hi, C.cont, C.inj, C.diff, C.up, by rw [C.root]; exact hz, fun x hx h2 => (C.free x hx h2).1, fun x hx h2 => image_mono Ico_subset_Icc_self (h1 x hx h2), h2⟩

/-- Near its end a path is its last part. -/
theorem last_eq (hβ : ContinuousOn β (Icc 0 t)) {v v' : ℝ} (hv : v ∈ Ico 0 t) (hv' : v' ∈ Ico 0 t) (hi : InjOn β (Icc v t)) (hi' : InjOn β (Icc v' t)) :
    ∀ᶠ y in 𝓝 (β t), y ∈ β '' Icc v t ↔ y ∈ β '' Icc v' t := by
  wlog h : v ≤ v' generalizing v v'
  · exact (this hv' hv hi' hi (le_of_not_ge h)).mono fun _ => Iff.symm
  have h1 : IsClosed (β '' Icc v v') := (isCompact_Icc.image_of_continuousOn (hβ.mono (Icc_subset_Icc hv.1 hv'.2.le))).isClosed
  have h2 : β t ∉ β '' Icc v v' := by
    rintro ⟨u, hu, e⟩
    have := hi ⟨hu.1, hu.2.trans hv'.2.le⟩ ⟨hv.2.le, le_rfl⟩ e
    exact absurd (this ▸ hu.2) (not_le.2 hv'.2)
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with y hy
  refine ⟨?_, fun h3 => image_mono (Icc_subset_Icc_left h) h3⟩
  rintro ⟨u, hu, rfl⟩
  exact ⟨u, ⟨(not_le.1 fun h3 => hy ⟨u, ⟨hu.1, h3⟩, rfl⟩).le, hu.2⟩, rfl⟩

theorem Cap.side (C : Cap K S h e β t O s ρ X g f α) (hz : (β t).im = 0) : 0 ≤ s.sign * (β t).re := by
  obtain ⟨_, -, -, hh⟩ := C.hcap hz
  have hm := hh.mono
  have hcu : Continuous fun u : ℝ => ((s.sign * u : ℝ) : ℂ) := by fun_prop
  have h1 : Tendsto (fun u : ℝ => s.sign * (f ((s.sign * u : ℝ) : ℂ)).re) (𝓝[>] 0) (𝓝 (s.sign * (β t).re)) := by
    have h2 : ContinuousWithinAt (fun u : ℝ => s.sign * (f ((s.sign * u : ℝ) : ℂ)).re) (Ico 0 2) 0 :=
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (C.cont.comp hcu.continuousOn fun u hu =>
        mem_chd (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_sg, abs_of_nonneg hu.1]; exact hu.2)))) 0 ⟨le_rfl, two_pos⟩
    have h3 := h2.tendsto
    simp only [mul_zero, Complex.ofReal_zero, C.root] at h3
    exact h3.mono_left (by rw [← nhdsWithin_Ioo_eq_nhdsGT two_pos]; exact nhdsWithin_mono _ Ioo_subset_Ico_self)
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT two_pos] with u hu
  exact (C.free _ (by show 0 < s.sign * (s.sign * u); rw [← mul_assoc, sg_sg, one_mul]; exact hu.1) (by rw [abs_sg, abs_of_pos hu.1]; exact hu.2.le)).2.le

/-- **Two launches at one landing go on together.** -/
theorem lateGo (hK : narrow K) (hS : Rigid (dual K) S) : LateGo K S h e := by
  intro β t ht hβ hm hz hn O O' s s' ρ ρ' X X' g g' f f' α α' C C'
  have hk : flowing (dual K) := ⟨N15_1.dual_pos hK.1, N15_1.dual_lt_four hK.1⟩
  have hss : s' = s := by
    have h1 := C.side hz; have h2 := C'.side hz
    cases s <;> cases s' <;> simp only [Side.sign] at h1 h2 ⊢ <;> exact absurd (by linarith) hn
  subst hss
  obtain ⟨v, hv, vi, c₁⟩ := C.hcap hz
  obtain ⟨v', hv', vi', c₂⟩ := C'.hcap hz
  obtain ⟨G, e₀, he₀, H₀, h₀⟩ := half_germ c₂ c₁ (C.root.trans C'.root.symm) (by rw [C'.root]; exact ⟨t, ⟨hv'.2.le, le_rfl⟩, rfl⟩)
    (by rw [C'.root]; exact last_eq hβ hv' hv vi' vi)
  obtain ⟨e₁, he₁, H, hG⟩ := gm_shrink H₀
  have hF : ∀ z ∈ ball (0 : ℂ) e₁, 0 ≤ z.im → G z ∈ closure (halfDisk 2) ∧ f' (G z) = f z := fun z hz => h₀ z (ball_subset_ball he₁ hz)
  obtain ⟨ϑ, ϑd, ϑe, ϑr⟩ := H.log
  have i₁ := C.inj.mono subset_closure
  have i₂ := C'.inj.mono subset_closure
  obtain ⟨n, hn⟩ := cap_fld (U := hWin) C.diff i₁ C.up C.lift C'.diff i₂ C'.up C'.lift C.field C'.field H (he₁.trans (he₀.trans one_le_two)) hG
    (fun z hz => (hF z hz.2 (le_of_lt hz.1)).2.symm) ϑd ϑe
  obtain ⟨a1, a2⟩ := one_cum s' ρ
  obtain ⟨b1, b2⟩ := one_cum s' ρ'
  have v1 := val_free (root_read C.good.reads a2) (root_read C'.good.reads b2) H ϑd ϑr hn
  have v2 := val_free (root_read C.good.reads a1) (root_read C'.good.reads b1) H ϑd ϑr hn
  have hn1 : chi (dual K) * (n * fullTurn) = 0 := by linarith
  have hn0 : n = 0 := by
    have h4 : 0 < fullTurn := by unfold fullTurn; positivity
    rcases mul_eq_zero.1 hn1 with h | h
    · exact absurd h (N62_8Fin.chi_pos hk).ne'
    · exact_mod_cast (mul_eq_zero.1 h).resolve_right h4.ne'
  have hρ : ρ = ρ' := by
    rw [hn1, sub_zero] at v2
    have h1 : s'.sign * lam (dual K) ≠ 0 := mul_ne_zero (by cases s' <;> simp [Side.sign]) (N14_1.lam_pos' hk.1).ne'
    linarith [mul_left_cancel₀ h1 v2]
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  obtain ⟨t₁, ht₁, σ, σ0, σc, σm, σr, σa, -⟩ := hS _ _ _ _ _ _ C.mem C'.mem (by rw [hρ]) G ϑ e₁ H.pos H.diff H.inj H.zero H.up ϑd ϑe
    (fun x hx => ⟨(H.real x hx).1, ϑr x hx⟩) (fun s y hy _ => one_sites _ _ s y hy) (fun s y hy _ _ _ => one_sites _ _ s y hy) hn (e₁ / 2)
    ⟨half_pos H.pos, half_lt_self H.pos⟩
  refine ⟨t₁, ht₁, σ, σ0, σc, σm, fun u hu => ⟨σr hu, ?_⟩⟩
  obtain ⟨z, z1, z2, z3, z4⟩ := σa u hu
  have h1 := hF z (mem_ball_zero_iff.2 z2) z1
  exact ⟨z, mem_chd z1 (z2.trans_le (he₁.trans (he₀.trans one_le_two))), G z, h1.1, z3, z4, h1.2.symm⟩

end IGBlueprint.Lib.N53_1Fin
