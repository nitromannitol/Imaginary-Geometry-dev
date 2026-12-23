import IGBlueprint.Lib.N28_2P9Def
import IGBlueprint.Lib.N28_2P2

/-!
# Node 28.2, piece P9: the strand behind the first contact for a positive gap

`chord_up`: a strand whose trace has no positive time at a rational real point is off the real line at times arbitrarily
close to the start of its chord. `room_of`: the wedge at a contact is the room behind it, with the past of the second line
on the side `e` of the base and the first line ahead of the contact on the other side. `contact_first`: a contact in the
sense of `Contact` is the first contact on both lines. `ae_high`: the strand behind the contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P9

/-- **The chord leaves the real line at once.** -/
theorem chord_up {w : Word} {a : Stage} (hr : N42_1Fin.Reg w a) (hl : a.life = ⊤)
    (ht : ∀ t : ℝ≥0, 0 < t → ∀ x : ℚ, a.η t ≠ ((x : ℝ) : ℂ)) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), value (a.path.run r) ∈ H := by
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [hl]; exact le_top
  have hup := N27_4Fin.reg_bar hr hl
  have hinj : Function.Injective a.η := fun s t h => hr.inj (hall s) (hall t) h
  have h0 : a.η 0 = 0 := hr.gen.1.1
  obtain ⟨σ, hσ⟩ := N27_4Fin.rides_ct (Γ := a.η) (ζ := ⊤) ⟨hr.cont.continuousOn, fun _ => hr.gen.2.2.2 hl⟩ hinj.injOn
    (by simp) (by rw [h0]; rfl) (fun t _ => hup t) 0 0
  have hpath : completedTrace a.η ⊤ = a.path := by rw [N5_2Fin.path_eq_ct hr.gen, hl]
  rw [hpath] at hσ
  have hpos : ∀ r ∈ Ico (0 : ℝ) 1, value (a.path.run r) = a.η (σ r) := fun r h => hσ.pos r h
  intro hev
  obtain ⟨d, hd, hd1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one' ℝ)).1 (hev.and (Ioo_mem_nhdsGT one_pos))
  have hd0 : (0 : ℝ) < d := hd
  have hreal : ∀ r ∈ Ioo 0 d, (a.η (σ r)).im = 0 := fun r h => by
    obtain ⟨h1, h2⟩ := hd1 h
    have h3 : a.η (σ r) ∉ H := by rw [← hpos r ⟨h2.1.le, h2.2⟩]; exact h1
    exact le_antisymm (not_lt.1 h3) (hup _)
  set c := d / 2 with hc
  have hc0 : 0 < c := half_pos hd0
  have hcd : c < d := half_lt_self hd0
  have hI : Icc 0 c ⊆ Ico 0 1 := fun r h => by
    rcases h.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact ⟨le_rfl, one_pos⟩
    · exact ⟨h.1, (hd1 ⟨h1, h.2.trans_lt hcd⟩).2.2⟩
  have hm0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hmc := hI ⟨hc0.le, le_rfl⟩
  have hg : ContinuousOn (fun r => (a.η (σ r)).re) (Icc 0 c) :=
    Complex.continuous_re.comp_continuousOn (hr.cont.comp_continuousOn (hσ.cont.mono hI))
  have hg0 : (a.η (σ 0)).re = 0 := by rw [hσ.zero, h0]; rfl
  have hgc : (a.η (σ c)).re ≠ 0 := fun h => by
    have h1 : a.η (σ c) = a.η 0 := by rw [h0]; exact Complex.ext h (hreal c ⟨hc0, hcd⟩)
    have h2 := hσ.mono hm0 hmc hc0
    rw [hσ.zero, hinj h1] at h2
    exact lt_irrefl _ h2
  -- a rational value strictly between the two ends
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℚ, (q : ℝ) ≠ 0 ∧ (q : ℝ) ∈ uIcc (a.η (σ 0)).re (a.η (σ c)).re := by
    rw [hg0]
    rcases lt_or_gt_of_ne hgc with h | h
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
      exact ⟨q, h2.ne, by rw [uIcc_of_ge h.le]; exact ⟨h1.le, h2.le⟩⟩
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
      exact ⟨q, h1.ne', by rw [uIcc_of_le h.le]; exact ⟨h1.le, h2.le⟩⟩
  have hg' : ContinuousOn (fun r => (a.η (σ r)).re) (uIcc 0 c) := by rwa [uIcc_of_le hc0.le]
  obtain ⟨r, hr1, hr2⟩ := intermediate_value_uIcc hg' hq
  rw [uIcc_of_le hc0.le] at hr1
  have hr0 : 0 < r := lt_of_le_of_ne hr1.1 fun h => hq0 (by rw [← hr2, ← h]; exact hg0)
  refine ht (σ r) (by rw [← hσ.zero]; exact hσ.mono hm0 (hI hr1) hr0) q ?_
  exact Complex.ext hr2 (hreal r ⟨hr0, hr1.2.trans_lt hcd⟩)

section Room

variable {e : Side} {Γ Δ : ℝ≥0 → ℂ} {xb : ℝ} {W : ℂ → ℂ} {α : ℂ → ℝ} {q : ℝ≥0 → ℂ} {s₁ t₁ : ℝ≥0} {κ : ℝ≥0 → ℝ≥0}
  {A B : Passage} {τa τb : ℝ → ℝ≥0} {t τ : ℝ}

/-- **The wedge at a contact is the room behind it.** -/
theorem room_of {K : Set ℂ} {c : Curve} (hV : N27_4Fin.View e Γ Δ xb W α q s₁ t₁ κ) (hK : Behind K B.pos τ W c)
    (hA : N27_4Fin.Rides A Γ ⊤ τa) (hB : N27_4Fin.Rides B Δ ⊤ τb) (ht : t ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hs₁ : τa t = s₁) (ht₁ : τb τ = t₁) : Room K e B.pos A.pos τ t W := by
  obtain ⟨V, hV0, hVr⟩ := hV.wedge.clock
  have hS0 : V.symm 0 = 0 := by rw [OrderIso.symm_apply_eq, hV0]
  have hSc : Continuous V.symm := V.symm.continuous
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hτ' : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hrim : ∀ u : ℝ, W ((e.sign * V.symm u : ℝ) : ℂ) = N27_4Fin.rim e Γ Δ s₁ t₁ xb u := fun u => by
    rw [hVr, V.apply_symm_apply]
  have hx : Tendsto (fun u : ℝ => e.sign * V.symm u) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun u : ℝ => e.sign * V.symm u := continuous_const.mul hSc
    simpa [hS0] using h1.tendsto 0
  refine ⟨hK.closed, hK.holo, hK.cont, hK.inj, hK.far, hK.maps, hK.off, hK.rim, ?_, ?_, ?_⟩
  · have h1 := hrim 0
    rw [hS0, mul_zero, Complex.ofReal_zero, N27_4Fin.rim_pos hV.meet le_rfl, N27_4Fin.back_zero] at h1
    rw [h1, hB.pos τ hτ', ht₁]
  · have hm : ∀ᶠ v in 𝓝[<] τ, v ∈ Ico (0 : ℝ) 1 ∧ v < τ := by
      filter_upwards [Ioo_mem_nhdsLT hτ.1] with v hv using ⟨⟨hv.1.le, hv.2.trans hτ.2⟩, hv.2⟩
    refine ⟨fun v => e.sign * V.symm ((t₁ : ℝ) - τb v), hx.comp ?_, hm.mono fun v hv => ?_⟩
    · have h1 := (NNReal.continuous_coe.tendsto _).comp ((hB.tendsto_left hτ).mono_right nhdsWithin_le_nhds)
      have h2 := (tendsto_const_nhds (x := (t₁ : ℝ))).sub h1
      rw [ht₁, sub_self] at h2
      exact h2
    · have h1 : (τb v : ℝ) < t₁ := by rw [← ht₁]; exact NNReal.coe_lt_coe.2 (hB.mono hv.1 hτ' hv.2)
      refine ⟨N27_4Fin.ray_of ?_, ?_⟩
      · rw [← hS0]; exact V.symm.strictMono (sub_pos.2 h1)
      · rw [hrim, N27_4Fin.rim_pos hV.meet (sub_pos.2 h1).le, N27_4Fin.back_time, hB.pos v hv.1]
  · have hm : ∀ᶠ r in 𝓝[>] t, r ∈ Ico (0 : ℝ) 1 ∧ t < r := by
      filter_upwards [Ioo_mem_nhdsGT ht.2] with r hr using ⟨⟨ht.1.le.trans hr.1.le, hr.2⟩, hr.1⟩
    refine ⟨fun r => e.sign * V.symm (-((τa r : ℝ) - s₁)), hx.comp ?_, hm.mono fun r hr => ?_⟩
    · have h0 : Tendsto τa (𝓝[>] t) (𝓝 (τa t)) := (hA.cont t ht').tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_id.mono_left nhdsWithin_le_nhds, hm.mono fun r hr => hr.1⟩)
      have h1 := (NNReal.continuous_coe.tendsto _).comp h0
      have h2 := (h1.sub (tendsto_const_nhds (x := (s₁ : ℝ)))).neg
      rw [hs₁, sub_self, neg_zero] at h2
      exact h2
    · have h1 : s₁ < τa r := by rw [← hs₁]; exact hA.mono ht' hr.1 hr.2
      have h2 : (s₁ : ℝ) < τa r := NNReal.coe_lt_coe.2 h1
      have h3 : V.symm (-((τa r : ℝ) - s₁)) < 0 := by
        rw [← hS0]; exact V.symm.strictMono (by linarith)
      refine ⟨?_, ?_⟩
      · have h4 := N27_4Fin.side_sq e
        have h5 : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
        show 0 < e.opp.sign * (e.sign * V.symm (-((τa r : ℝ) - s₁)))
        rw [h5]
        calc (0 : ℝ) < -V.symm (-((τa r : ℝ) - s₁)) := neg_pos.2 h3
          _ = -(e.sign * e.sign) * V.symm (-((τa r : ℝ) - s₁)) := by rw [h4]; ring
          _ = _ := by ring
      · rw [hrim, N27_4Fin.rim_neg _ h1.le, hA.pos r hr.1]

/-- **A contact is the first one on both lines.** -/
theorem contact_first (hC : Contact A B e t τ) (hA : N27_4Fin.Rides A Γ ⊤ τa) (hB : N27_4Fin.Rides B Δ ⊤ τb)
    {s₀ t₀ : ℝ≥0} (hm : Γ s₀ = Δ t₀) (h1 : ∀ s u, Γ s = Δ u → s₀ ≤ s ∧ t₀ ≤ u) : τa t = s₀ ∧ τb τ = t₀ := by
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨hC.ht.1.le, hC.ht.2⟩
  have hτ' : τ ∈ Ico (0 : ℝ) 1 := ⟨hC.hτ.1.le, hC.hτ.2⟩
  have h2 : Γ (τa t) = Δ (τb τ) := by rw [← hA.pos t ht', ← hB.pos τ hτ']; exact hC.meet
  obtain ⟨h3, h4⟩ := h1 _ _ h2
  have h5 : τb τ = t₀ := by
    refine le_antisymm ?_ h4
    by_contra! hlt
    obtain ⟨v, hv, rfl⟩ := hB.surj t₀ ENNReal.coe_lt_top
    obtain ⟨r, hr, rfl⟩ := hA.surj s₀ ENNReal.coe_lt_top
    obtain ⟨S, hS, hmiss⟩ := hC.new
    refine hmiss v ⟨hv.1, (hB.mono.lt_iff_lt hv hτ').1 hlt⟩ r
      ⟨hr.1, ((hA.mono.le_iff_le hr ht').1 h3).trans hS.1.le⟩ ?_
    rw [hA.pos r hr, hB.pos v hv, hm]
  exact ⟨ride_inj hA (by rw [h2, h5, hm]), h5⟩

end Room

/-- LAW part 2: the strand behind the contact for a positive gap. -/
theorem ae_high {k : ℝ} (hk : flowing k) {α β : ℝ} {e : Side} (hg : 0 < e.sign * (gateOf k 0 e.sign α β).height k) :
    ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
      let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
      ∀ t τ : ℝ, Contact a b e t τ → ∃ (f : ℂ → ℂ) (c : Curve), Behind (a.earlier 1 ∪ b.earlier τ) b.pos τ f c ∧
        (∃ᶠ r in 𝓝[>] (0 : ℝ), value (c.run r) ∈ H) ∧ Room (a.earlier 1 ∪ b.earlier τ) e b.pos a.pos τ t f := by
  have hsg : (0 : ℝ) ≠ e.sign := (N27_4Fin.side_ne e).symm
  have ho : (gateOf k 0 e.sign α β).ordered k e := ⟨gateOf_valid hsg, by
    show 0 < e.sign * (e.sign - 0)
    rw [sub_zero, N27_4Fin.side_sq]; exact one_pos, hg⟩
  have hP : IsProbabilityMeasure (gateOf k 0 e.sign α β).steps.law := N42_1Fin.prob_law hk ho.1.1
  have hgff := N27_4Fin.gff_law ho.1.1
  obtain ⟨hw, hw', hbtw⟩ := gate_goal k α β e hk ho
  obtain ⟨Γ, Δ, ζ, ξ, hL⟩ := N27_4Fin.exists_orderedLines hk ho
  obtain ⟨m, hm, E, W, φ, s₀, t₀, a, hW, hR, Y, _, y, F, b, hY⟩ := gate_pasts hk ho hw hw' hL
  obtain ⟨Z, _, E', z, f, γ, x, hF, hS⟩ := familyGoal HField Y _ k β m e id E W φ a y F b hk hm hW.mE.nullMeasurableSet
    hW.plate hY
  filter_upwards [N27_4Fin.ae_full hk ho.1.1 hgff hw hL.first, N27_4Fin.ae_full hk ho.1.1 hgff hw' hL.second,
    hbtw Γ Δ ζ ξ hL, hL.rides, hL.start, hW.hit, hR, hS, ae_all_iff.2 fun i => (hF i).good hk hm]
    with h g1 g2 g3 g4 g5 g6 g7 g8 g9 A B t τ hC
  obtain ⟨⟨τa, ra⟩, τb, rb⟩ := g4
  rw [g1.1] at ra
  rw [g2.1] at rb
  have hE : h ∈ E := g6 ⟨τa t, τb τ, by
    rw [← ra.pos t ⟨hC.ht.1.le, hC.ht.2⟩, ← rb.pos τ ⟨hC.hτ.1.le, hC.hτ.2⟩]; exact hC.meet⟩
  obtain ⟨ψ, φ', A₀, B₀, h1, -⟩ := g7 hE
  obtain ⟨ρ, h2⟩ := raw_scene h1 g3.1 g3.2
  obtain ⟨⟨i, hi, -, h3⟩, -⟩ := g8 hE
  have hgood := g9 i hi
  rw [h3] at hgood
  obtain ⟨e1, e2⟩ := contact_first hC ra rb h1.meet h1.first
  have hB := step_goal e _ _ _ _ _ _ _ _ _ A B τa τb τ h2.view₀ g5.2.1 g1.2.1.2.2.2 h1.reg.gen h1.life hgood.1 hgood.2
    ra rb hC.hτ e2
  exact ⟨_, _, hB, chord_up h1.reg h1.life h1.thin, room_of h2.view₀ hB ra rb hC.ht hC.hτ e1 e2⟩

end IGBlueprint.Lib.N28_2P9
