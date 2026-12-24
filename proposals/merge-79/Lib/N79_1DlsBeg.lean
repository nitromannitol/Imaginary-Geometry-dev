import IGBlueprint.Lib.N79_1DlsGeo

/-!
# 79.1, `TailSame`: the two tails begin together, without probability

`tails_begin`. The lifts of line 2 of `I` to the strip of `J₁` from the time of the force mark of `J₁` and from the time of the
force mark of `J` agree where both are defined, and the second time is the later one. So line 2 of `J₁` passes, from the point
of the force mark of `J` on, through the points of the tail, and the lifts to the strip of `J` agree too.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dls

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Root79XCover Set Filter Topology IGBlueprint.Lib.N79_1RingEdge
open scoped Real Classical

/-- Two simple curves which run together from their starts have a common beginning, as short as one likes. -/
theorem subarc_of_run {C D : Curve} (hC : C.Simple) (hD : D.Simple) {b s β : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (h0 : 0 < β)
    (hβ : β ≤ b) (b1 : b ≤ 1) (e0 : C.run 0 = D.run 0) (e : C.run '' Icc 0 s = D.run '' Icc 0 β) :
    (C.part 0 s).subarc (D.part 0 b) := by
  have b0 : 0 < b := h0.trans_le hβ
  have r : β / b ∈ unitInterval := ⟨div_nonneg h0.le b0.le, (div_le_one b0).2 hβ⟩
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, β / b, r, ?_⟩
  rw [IGBlueprint.Lib.N1_1.part_part D ⟨b0.le, b1⟩ r, mul_div_cancel₀ _ b0.ne',
    IGBlueprint.Lib.N79_1Nest.part_eq_part hC hD hs ⟨h0, hβ.trans b1⟩ e e0]

variable {I J J₁ : AnnularCut} {A A₁ B G : Curve} {T T₁ : ℝ} {Φ Φc Φ₀ Φ₁ Ψ : ℂ → ℂ}

/-- **The two tails begin together.** -/
theorem tails_begin (g₁ : Grown I J₁ A₁ T₁ Φ₀) (c₁ : Closes I J₁ Φ₀ Φ₁) (g : Grown I J A T Φ) (c : Closes I J Φ Φc)
    (Ψc : ContinuousOn Ψ (closedStrip J.modulus)) (Ψm : MapsTo Ψ (closedStrip J.modulus) (closedStrip J₁.modulus))
    (Ψe : EqOn (Φ₁ ∘ Ψ) Φc (closedStrip J.modulus)) (hsec : Second I A₁ G) (hB₁ : A₁.Prefix B) (hB : A.Prefix B)
    (ho : I.ordered (B, G)) (hfin : LineFinite B) {L C C₂ B' C' : Curve} (hLs : L.Simple)
    (hLt : L.trace ⊆ I.strip ∪ I.base) {σ : ℝ} (hσ : σ ∈ Ioc (0:ℝ) 1) (hL : ∀ t ∈ Icc (0:ℝ) 1, L.run t = G.run (σ * t))
    (rat : ∀ t ∈ Ioo (0:ℝ) 1, ∀ q : ℚ, L.run t ≠ pt (((q:ℝ):ℂ) * Complex.I))
    (h : IsStoppedTail I J Φc L C) (h₂ : IsStoppedTail I J₁ Φ₁ L C₂) (hBs : B'.Simple)
    (h' : IsStoppedTail J₁ J Ψ B' C') (nest : C₂.Prefix B' ∨ B'.Prefix C₂) {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 1) :
    ∃ b' : ℝ, 0 < b' ∧ b' ≤ 1 ∧ (C.part 0 b').subarc (C'.part 0 b) := by
  have gfin : LineFinite G := IGBlueprint.Root79TailDeep.lineFinite_of hsec.trace
  have ns : NoStop J Φc := fun z a b hab zc zi zm => IGBlueprint.Root79Back.not_const g c hab zc zi zm
  have ns₁ : NoStop J₁ Φ₁ := fun z a b hab zc zi zm => IGBlueprint.Root79Back.not_const g₁ c₁ hab zc zi zm
  obtain ⟨T₀, h0, k, kc, km, kI, k0, k1, hk⟩ := tail_clock g.markJ hLs c.cont ns h
  obtain ⟨T₂, h2, k₂, kc₂, km₂, kI₂, k0₂, k1₂, hk₂⟩ := tail_clock g₁.markJ hLs c₁.cont ns₁ h₂
  obtain ⟨T₃, h3, k₃, kc₃, km₃, kI₃, k0₃, k1₃, hk₃⟩ := tail_clock g.markJ hBs Ψc (noStop_comp ns Ψe) h'
  have sr := fun (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) => strip_run g.markJ h.2.2.2.2 hu
  have sr₂ := fun (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) => strip_run g₁.markJ h₂.2.2.2.2 hu
  have sr₃ := fun (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) => strip_run g.markJ h'.2.2.2.2 hu
  set x : ℝ → ℂ := fun t => value (C.run (k t)) with hx
  set x₂ : ℝ → ℂ := fun t => value (C₂.run (k₂ t)) with hx₂
  set x₃ : ℝ → ℂ := fun t => value (C'.run (k₃ t)) with hx₃
  have xc : ContinuousOn x (Icc T₀ 1) := (cont_value fun u hu => (sr u hu).1).comp kc kI
  have xc₂ : ContinuousOn x₂ (Icc T₂ 1) := (cont_value fun u hu => (sr₂ u hu).1).comp kc₂ kI₂
  have xc₃ : ContinuousOn x₃ (Icc T₃ 1) := (cont_value fun u hu => (sr₃ u hu).1).comp kc₃ kI₃
  have xm : ∀ t ∈ Icc T₀ 1, x t ∈ closedStrip J.modulus := fun t ht => Ico_subset_Icc_self (sr _ (kI ht)).2
  have xm₂ : ∀ t ∈ Icc T₂ 1, x₂ t ∈ closedStrip J₁.modulus := fun t ht => Ico_subset_Icc_self (sr₂ _ (kI₂ ht)).2
  have xm₃ : ∀ t ∈ Icc T₃ 1, x₃ t ∈ closedStrip J.modulus := fun t ht => Ico_subset_Icc_self (sr₃ _ (kI₃ ht)).2
  have v : ∀ t ∈ Icc T₀ 1, value (L.run t) = Φc (x t) := fun t ht => by rw [hk t ht]; rfl
  have v₂ : ∀ t ∈ Icc T₂ 1, value (L.run t) = Φ₁ (x₂ t) := fun t ht => by rw [hk₂ t ht]; rfl
  have v₃ : ∀ t ∈ Icc T₃ 1, value (B'.run t) = Ψ (x₃ t) := fun t ht => by rw [hk₃ t ht]; rfl
  have st : x T₀ = J.force * Complex.I := by
    show value (C.run (k T₀)) = _
    rw [k0, show C.run 0 = J.start true from h.2.2.1]; rfl
  have st₂ : x₂ T₂ = J₁.force * Complex.I := by
    show value (C₂.run (k₂ T₂)) = _
    rw [k0₂, show C₂.run 0 = J₁.start true from h₂.2.2.1]; rfl
  have st₃ : x₃ T₃ = J.force * Complex.I := by
    show value (C'.run (k₃ T₃)) = _
    rw [k0₃, show C'.run 0 = J.start true from h'.2.2.1]; rfl
  have I0 : T₀ ∈ Icc T₀ 1 := left_mem_Icc.2 h0.2.le
  have I2 : T₂ ∈ Icc T₂ 1 := left_mem_Icc.2 h2.2.le
  have I3 : T₃ ∈ Icc T₃ 1 := left_mem_Icc.2 h3.2.le
  have through : ∀ w ∈ closedStrip J.modulus, Φc w = Φ₁ (Ψ w) := fun w hw => (Ψe hw).symm
  -- the time of the force mark of `J₁` is not later
  have le : T₂ ≤ T₀ := by
    refine force_later g₁ c₁ hsec hB₁ ho hfin hLs hLt hσ hL rat h0 h2 ?_ (y := fun t => Ψ (x t))
      (fun t ht => Ψm (xm t ht)) fun t ht => (v t ht).trans (through _ (xm t ht))
    rw [hk₂ T₂ I2]
    exact congrArg (fun w => pt (Φ₁ w)) st₂
  have sub2 : Icc T₀ 1 ⊆ Icc T₂ 1 := Icc_subset_Icc_left le
  -- the two lifts to `J₁` agree
  have ag : EqOn (fun t => Ψ (x t)) x₂ (Icc T₀ 1) := by
    refine lifts_agree g₁ c₁ h0.2 (Ψc.comp xc xm) (xc₂.mono sub2) (fun t ht => Ψm (xm t ht))
      (fun t ht => xm₂ t (sub2 ht)) (fun t ht => ?_) fun s u s0 su u1 => ?_
    · rw [← through _ (xm t ht), ← v t ht, v₂ t (sub2 ht)]
    · obtain ⟨s', u', a1, a2, a3, off⟩ := dense_part g₁.markI hB₁ ho hfin gfin g₁.time hσ hL (h0.1.trans s0) su u1
      have m : s' ∈ Icc s u := ⟨a1, a2.le.trans a3⟩
      refine ⟨s', m, fun n w hw => ?_⟩
      have mI : s' ∈ Icc T₀ 1 := ⟨s0.trans m.1, m.2.trans u1⟩
      have := off s' (left_mem_Icc.2 a2.le) n w hw
      rwa [v s' mI, through _ (xm s' mI)] at this
  -- line 2 of `J₁` runs through the points of the tail
  have aI : k₂ T₀ ∈ Ico (0:ℝ) 1 := by
    refine ⟨(kI₂ (sub2 I0)).1, ?_⟩
    rw [← k1₂]
    exact km₂ (sub2 I0) (right_mem_Icc.2 h2.2.le) h0.2
  have meet : C₂.run (k₂ T₀) = B'.run T₃ := by
    rw [(sr₂ _ (kI₂ (sub2 I0))).1, hk₃ T₃ I3]
    refine congrArg pt ?_
    show x₂ T₀ = Ψ (x₃ T₃)
    rw [← ag I0, st₃]
    show Ψ (x T₀) = _
    rw [st]
  obtain ⟨a₁, ha₁, m, m0, hm, run⟩ := nested_clock h₂.2.1 hBs nest aI h3 meet
  set u : ℝ → ℝ := fun t => m * k₂ t with hu
  have uc : ContinuousOn u (Icc T₀ 1) := continuousOn_const.mul (kc₂.mono sub2)
  have uT : u T₀ = T₃ := hm
  obtain ⟨t₁, ht₁, ta, tb⟩ : ∃ t₁ ∈ Ioc T₀ 1, k₂ t₁ ≤ a₁ ∧ (u t₁ ∈ Icc T₃ 1 → k₃ (u t₁) ≤ b) := by
    have e1 : ∀ᶠ t in 𝓝[Icc T₀ 1] T₀, k₂ t < a₁ := ((kc₂.mono sub2) T₀ I0).eventually (gt_mem_nhds ha₁.1)
    have e2 : ∀ᶠ y in 𝓝[Icc T₃ 1] T₃, k₃ y < b := (kc₃ T₃ I3).eventually (gt_mem_nhds (by rw [k0₃]; exact b0))
    have e3 : ∀ᶠ t in 𝓝[Icc T₀ 1] T₀, u t ∈ Icc T₃ 1 → k₃ (u t) < b := by
      have := (uc T₀ I0).eventually (eventually_nhdsWithin_iff.1 (uT ▸ e2 : ∀ᶠ y in 𝓝[Icc T₃ 1] (u T₀), k₃ y < b))
      exact this
    obtain ⟨r, r0, hr⟩ := Metric.mem_nhdsWithin_iff.1 (e1.and e3)
    have lt : T₀ < min 1 (T₀ + r/2) := lt_min h0.2 (by linarith)
    obtain ⟨p1, p2⟩ := hr (show min 1 (T₀ + r/2) ∈ Metric.ball T₀ r ∩ Icc T₀ 1 from ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 lt)]
      linarith [min_le_right (1:ℝ) (T₀ + r/2)], lt.le, min_le_left _ _⟩)
    exact ⟨_, ⟨lt, min_le_left _ _⟩, p1.le, fun h => (p2 h).le⟩
  have sub1 : Icc T₀ t₁ ⊆ Icc T₀ 1 := Icc_subset_Icc_right ht₁.2
  have I1 : t₁ ∈ Icc T₀ t₁ := right_mem_Icc.2 ht₁.1.le
  have kr : ∀ t ∈ Icc T₀ t₁, k₂ t ∈ Icc (k₂ T₀) a₁ := fun t ht =>
    ⟨km₂.monotoneOn (sub2 I0) (sub2 (sub1 ht)) ht.1,
      (km₂.monotoneOn (sub2 (sub1 ht)) (sub2 (sub1 I1)) ht.2).trans ta⟩
  have um : ∀ t ∈ Icc T₀ t₁, u t ∈ Icc T₃ 1 := fun t ht =>
    ⟨by rw [← hm]; exact mul_le_mul_of_nonneg_left (kr t ht).1 m0.le, (run _ (kr t ht)).1.2⟩
  have umono : StrictMonoOn u (Icc T₀ t₁) := fun p hp q hq hpq =>
    mul_lt_mul_of_pos_left (km₂ (sub2 (sub1 hp)) (sub2 (sub1 hq)) hpq) m0
  -- the two lifts to `J` agree
  have ag' : EqOn x (fun t => x₃ (u t)) (Icc T₀ t₁) := by
    refine lifts_agree g c ht₁.1 (xc.mono sub1) (xc₃.comp (uc.mono sub1) um) (fun t ht => xm t (sub1 ht))
      (fun t ht => xm₃ _ (um t ht)) (fun t ht => ?_) fun s q s0 sq q1 => ?_
    · rw [through _ (xm t (sub1 ht)), through _ (xm₃ _ (um t ht)), ← v₃ _ (um t ht)]
      show Φ₁ ((fun t => Ψ (x t)) t) = Φ₁ (value (B'.run (m * k₂ t)))
      rw [ag (sub1 ht), (run _ (kr t ht)).2]
    · obtain ⟨s', u', a1, a2, a3, off⟩ := dense_part g.markI hB ho hfin gfin g.time hσ hL (h0.1.trans s0) sq
        (q1.trans ht₁.2)
      have mm : s' ∈ Icc s q := ⟨a1, a2.le.trans a3⟩
      refine ⟨s', mm, fun n w hw => ?_⟩
      have := off s' (left_mem_Icc.2 a2.le) n w hw
      rwa [v s' ⟨s0.trans mm.1, mm.2.trans (q1.trans ht₁.2)⟩] at this
  -- the common beginning
  have same : ∀ t ∈ Icc T₀ t₁, C.run (k t) = C'.run (k₃ (u t)) := fun t ht => by
    rw [(sr _ (kI (sub1 ht))).1, (sr₃ _ (kI₃ (um t ht))).1]
    exact congrArg pt (ag' ht)
  have J0 : T₀ ∈ Icc T₀ t₁ := left_mem_Icc.2 ht₁.1.le
  have im1 : k '' Icc T₀ t₁ = Icc 0 (k t₁) := by
    rw [← k0]; exact (kc.mono sub1).image_Icc_of_monotoneOn ht₁.1.le (km.monotoneOn.mono sub1)
  have im2 : (fun t => k₃ (u t)) '' Icc T₀ t₁ = Icc 0 (k₃ (u t₁)) := by
    have := ContinuousOn.image_Icc_of_monotoneOn (f := fun t => k₃ (u t)) ht₁.1.le (kc₃.comp (uc.mono sub1) um)
      fun p hp q hq hpq => km₃.monotoneOn (um p hp) (um q hq) (umono.monotoneOn hp hq hpq)
    rw [this]
    show Icc (k₃ (u T₀)) _ = _
    rw [uT, k0₃]
  have kpos : 0 < k t₁ := by rw [← k0]; exact km I0 (sub1 I1) ht₁.1
  have βpos : 0 < k₃ (u t₁) := by
    rw [← k0₃, ← uT]
    exact km₃ (um T₀ J0) (um t₁ I1) (umono J0 I1 ht₁.1)
  refine ⟨k t₁, kpos, (kI (sub1 I1)).2, subarc_of_run h.2.1 h'.2.1 ⟨kpos, (kI (sub1 I1)).2⟩ βpos (tb (um t₁ I1)) b1 ?_ ?_⟩
  · have := same T₀ J0
    rwa [k0, uT, k0₃] at this
  · rw [← im1, ← im2, image_image, image_image]
    exact image_congr same

end IGBlueprint.Lib.N79_1Dls
