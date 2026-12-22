import IGBlueprint.Lib.N34_4SlotRead
import IGBlueprint.Lib.N34_4SlotStop
import IGBlueprint.Lib.N34_4SlotSupply
import IGBlueprint.Lib.N27_4_ClearCore

/-!
# Node 34.4: the slot record is a landing of the stage after the cut

The slot version of the transition of node 27.4: on a held cut, the segment and field of a slot
record are those of a launch at the landing of the stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_4 IGBlueprint.N27_4HeldCut IGBlueprint.N27_4CapBoundary
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv logDerivFwd)
open Sec2.Assembly Exist.Param12

private theorem cast_coordField {U V W : Window} (h : U = V) (f : ℂ → ℂ) (a : ℂ → ℝ)
    (σ : ℝ) (x : Fld W) :
    cast (congrArg Fld h) (coordField U f a σ x) = coordField V f a σ x := by
  subst h
  rfl

/-- A holomorphic injective map sends open subsets of a convex open set to open sets. -/
private theorem isOpen_image_of_injOn {f : ℂ → ℂ} {D U : Set ℂ} (hD : IsOpen D)
    (hDc : Convex ℝ D) (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) (hU : IsOpen U)
    (hUD : U ⊆ D) (h2 : ∃ x ∈ D, ∃ y ∈ D, x ≠ y) : IsOpen (f '' U) := by
  rcases (hf.analyticOnNhd hD).is_constant_or_isOpen hDc.isPreconnected with ⟨w, hw⟩ | h
  · obtain ⟨x, hx, y, hy, hxy⟩ := h2
    exact absurd (hi hx hy ((hw x hx).trans (hw y hy).symm)) hxy
  · exact h U hUD hU

/-- A simple curve that meets `f₀ '' interior M` only on the image of the arc `a` misses the image
of a chart that lies in the interior of `M` and off the arc. -/
theorem slot_miss {F f₀ : ℂ → ℂ} {η : ℝ≥0 → ℂ} {M : Set ℂ} {a : ℝ → ℂ}
    (hη : Continuous η) (hηi : Function.Injective η)
    (hf₀d : DifferentiableOn ℂ f₀ H) (hf₀i : InjOn f₀ H)
    (hclear : ∀ t, η t ∈ f₀ '' interior M → η t ∈ f₀ '' (a '' Icc 0 1))
    (haH : MapsTo a (Ioo 0 1) H)
    (hFd : DifferentiableOn ℂ F (halfDisk 4)) (hFi : InjOn F (halfDisk 4))
    (hFm : MapsTo F (halfDisk 4) (interior M)) (hMH : interior M ⊆ H)
    (hdis : Disjoint (F '' halfDisk 4) (a '' Icc 0 1)) :
    ∀ z ∈ halfDisk 4, f₀ (F z) ∉ Set.range η := by
  rintro z hz ⟨t, ht⟩
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : Convex ℝ H := convex_halfSpace_im_gt 0
  have hDo : IsOpen (halfDisk 4) := hHo.inter isOpen_ball
  have hDc : Convex ℝ (halfDisk 4) := hHc.inter (convex_ball _ _)
  have h2D : ∃ x ∈ halfDisk 4, ∃ y ∈ halfDisk 4, x ≠ y := by
    have hm : ∀ r : ℝ, 0 < r → r < 4 → (r : ℂ) * I ∈ halfDisk 4 := fun r h0 h4 => by
      refine ⟨?_, ?_⟩
      · show 0 < ((r : ℂ) * I).im
        simpa using h0
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos h0]
        exact h4
    refine ⟨_, hm 1 one_pos (by norm_num), _, hm 2 two_pos (by norm_num), fun h => ?_⟩
    have := congrArg Complex.im h
    norm_num at this
  have hUo : IsOpen (F '' halfDisk 4) :=
    isOpen_image_of_injOn hDo hDc hFd hFi hDo Subset.rfl h2D
  have hUH : F '' halfDisk 4 ⊆ H := by
    rintro _ ⟨x, hx, rfl⟩
    exact hMH (hFm hx)
  have h2H : ∃ x ∈ H, ∃ y ∈ H, x ≠ y := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h2D
    exact ⟨x, hx.1, y, hy.1, hxy⟩
  have hVo : IsOpen (f₀ '' (F '' halfDisk 4)) :=
    isOpen_image_of_injOn hHo hHc hf₀d hf₀i hUo hUH h2H
  have htT : η t ∈ f₀ '' (F '' halfDisk 4) := by
    rw [ht]
    exact mem_image_of_mem f₀ (mem_image_of_mem F hz)
  have hfin : (η ⁻¹' (f₀ '' (F '' halfDisk 4))).Finite := by
    refine (Set.Finite.preimage (s := {f₀ (a 0), f₀ (a 1)}) hηi.injOn
      (Set.toFinite _)).subset fun s hs => ?_
    obtain ⟨u, hu, hus⟩ := hs
    have huM : u ∈ interior M := by
      obtain ⟨x, hx, rfl⟩ := hu
      exact hFm hx
    obtain ⟨v, ⟨r, hr, hrv⟩, hvs⟩ := hclear s ⟨u, huM, hus⟩
    show η s ∈ ({f₀ (a 0), f₀ (a 1)} : Set ℂ)
    rcases hr.1.eq_or_lt with h0 | h0
    · exact Or.inl (by rw [← hvs, ← hrv, ← h0])
    rcases hr.2.eq_or_lt with h1 | h1
    · exact Or.inr (show η s = f₀ (a 1) by rw [← hvs, ← hrv, h1])
    · exfalso
      have hvH : v ∈ H := hrv ▸ haH ⟨h0, h1⟩
      have huv : u = v := hf₀i (hUH hu) hvH (hus.trans hvs.symm)
      exact Set.disjoint_left.1 hdis hu ⟨r, hr, hrv.trans huv.symm⟩
  obtain ⟨u, htu, hsub⟩ := exists_Ico_subset_of_mem_nhds ((hVo.preimage hη).mem_nhds htT)
    (exists_gt t)
  exact (Set.Ico_infinite htu) (hfin.subset hsub)

/-- On a held cut the segment and the field of a slot record are those of a launch at the landing
of the stage, and the launch is read from the chart of the record. -/
theorem slot_transition {k d β θ θ' : ℝ} {e : Side} {W₀ : Window} {M : Set ℂ} {c₁ c₂ : Curve}
    {F : ℂ → ℂ} {R : RecordCap} {w : Fld W₀}
    (hk : flowing k) (hd : 0 < d)
    (hF : SlotCap F M c₁ c₂ R.old R.incoming)
    (hR : R.valid e (boundaryPassage k θ c₁) (boundaryPassage k θ' c₂))
    (hE : EqOn F R.chart.f (closure (halfDisk 2)))
    (hMW : M ⊆ points W₀) (hWH : points W₀ ⊆ H)
    (hFint : MapsTo F (closure (halfDisk 4)) (interior M))
    {uq q : ℝ} (hq : q < R.incoming)
    (hgap : ∀ u ∈ Ico q R.incoming, value (c₂.run u) ∉ (fun u => value (c₁.run u)) '' Icc 0 uq)
    (hopp : F '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-4) 4)) ⊆
      (fun u => value (c₁.run u)) '' Ioc R.old uq)
    (hdis : Disjoint (F '' halfDisk 4) ((fun u => value (c₁.run u)) '' Icc 0 1))
    (haH : MapsTo (fun u => value (c₁.run u)) (Ioo 0 1) H)
    -- the reference receiver
    {Rcv : Stage} (hRc : Continuous Rcv.η) (hRi : Function.Injective Rcv.η)
    {f₀ : ℂ → ℂ}
    (hclear : ∀ t, Rcv.η t ∈ f₀ '' interior M →
      Rcv.η t ∈ f₀ '' ((fun u => value (c₁.run u)) '' Icc 0 1))
    -- the stage after the cut
    {Q_q : Stage} {B_q : ℝ≥0 → ℝ} {P : ℂ → ℂ} {X : ℝ → ℝ} {φ_y : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hcut : PocketCut e.opp.sign Q_q P f₀ (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ_y s₁ t₀)
    (hpast : ∀ u ∈ Ioc (0 : ℝ) t₀, value (c₂.run u) ∉ M)
    (hbank : ∀ x : ℝ, 1 < e.opp.sign * x → P x ∈ Set.range Rcv.η)
    (hQ_hp : IsIntegratedSLEPath k (Word.one e.opp e.opp.sign (d / lam k - 2)).xL
      (Word.one e.opp e.opp.sign (d / lam k - 2)).xR
      (Word.one e.opp e.opp.sign (d / lam k - 2)).ρL
      (Word.one e.opp e.opp.sign (d / lam k - 2)).ρR Q_q.W
      (fun i => Q_q.toDrive.left (Word.one e.opp e.opp.sign (d / lam k - 2)) i)
      (fun i => Q_q.toDrive.right (Word.one e.opp e.opp.sign (d / lam k - 2)) i) B_q Q_q.life)
    -- the pocket chart and the fields
    {Φ_q Φ_qInv : ℂ → ℂ} {α_q : ℂ → ℝ} {h_q : HField}
    {U_q : Set ℂ} {a₀ : ℂ → ℝ} {h_B : HField}
    (hw_eq : shift w (β * chi k) = coordField W₀ f₀ a₀ (chi k) h_B)
    (hhq_eq : ∀ (V : Window) (ψ : ℂ → ℂ) (α : ℂ → ℝ),
      MapsTo ψ (points V) H → MapsTo (Φ_qInv ∘ ψ) (points V) U_q →
      DifferentiableOn ℂ ψ (points V) → InjOn ψ (points V) → ContinuousOn α (points V) →
      coordField V ψ α (chi k) h_q =
        coordField V (Φ_qInv ∘ ψ) (fun z => α_q (ψ z) + α z) (chi k) h_B)
    (hUq_sub : U_q ⊆ H)
    (hΦq_d : DifferentiableOn ℂ Φ_q U_q)
    (hΦqInv_spec : ∀ ζ ∈ H, Φ_qInv ζ ∈ U_q ∧ Φ_q (Φ_qInv ζ) = ζ)
    (hΦqInv_d : DifferentiableOn ℂ Φ_qInv H) (hΦqInv_l : Lift H Φ_qInv α_q)
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_inj : InjOn f₀ H) (hf₀_H : MapsTo f₀ H H)
    (hf₀_l : Lift H f₀ a₀) (hP : EqOn P Φ_qInv H)
    (hang : CutAngle Q_q P f₀ α_q a₀ (fun u => value (c₂.run u)) φ_y t₀
      (boundaryPassage k θ' c₂).arg) :
    let w_q := Word.one e.opp e.opp.sign (d / lam k - 2)
    let N := N6_3Nest.semiNest 1
    let τ := φ_y R.incoming
    ∃ L : Launch,
      Q_q.landingEnd w_q e.opp (d / lam k - 2) τ ∧ L.word = Q_q.reword w_q τ ∧
      L.word = Word.one e.opp 0 (d / lam k - 2) ∧ L.valid N ∧
      (Launch.mk (Word.one e.opp 0 (d / lam k - 2)) id (fun _ => 0)).matchesOn N k L ∧
      DifferentiableOn ℂ (localCoord L.embed) (Metric.ball 0 4) ∧
      (∀ z ∈ halfDisk 4,
        Φ_q (f₀ (F z)) ∈ (N37_3.lchart Q_q.toDrive.realDriver τ).dom ∧
        localCoord L.embed z = (N37_3.lchart Q_q.toDrive.realDriver τ).1 (Φ_q (f₀ (F z)))) ∧
      (∀ z ∈ halfDisk 2, L.arg z = vertDerivArgLift (deriv (localCoord L.embed)) z) ∧
      (R.segment (boundaryPassage k θ' c₂),
          coordField (hCap 2) R.chart.f R.arg (chi k) (shift w (β * chi k))) =
        (L.segment N (Q_q.liftedFuture τ),
          cast (congrArg Fld (show N.middle.inside = hCap 2 by
            change hCap (2 * 1) = hCap 2
            norm_num)) (L.localField N k (Q_q.active k h_q τ))) := by
  intro w_q N τ
  have hMH : M ⊆ H := hMW.trans hWH
  have hR' := hR
  obtain ⟨-, -, haold, hfin, hinc, ⟨x, y, hreal, -⟩, -⟩ := hR'
  obtain ⟨-, -, -, -, -, h0a, h0b, -⟩ := hreal
  have hs₀ : R.old ∈ Ioo (0 : ℝ) 1 := ⟨haold.1, haold.2.1⟩
  have h0t : 0 < R.incoming := hinc.1
  have ht₁ : R.incoming < 1 := hinc.2.trans hfin.2.1
  have hsm : R.old < min uq 1 := by
    refine lt_min ?_ hs₀.2
    obtain ⟨x, hx, hx4⟩ : ∃ x : ℝ, x ∈ e.opp.ray ∧ x ∈ Icc (-4 : ℝ) 4 := by
      cases e
      · exact ⟨1, by simp [Side.opp, Side.ray, Side.sign], by norm_num⟩
      · exact ⟨-1, by simp [Side.opp, Side.ray, Side.sign], by norm_num⟩
    obtain ⟨u, hu, -⟩ := hopp (mem_image_of_mem F (mem_image_of_mem _ ⟨hx, hx4⟩))
    exact hu.1.trans_le hu.2
  have hland : value (c₁.run R.old) = value (c₂.run R.incoming) := h0a.symm.trans h0b
  have h0D : (0 : ℂ) ∈ closure (halfDisk 4) := by
    rw [closure_halfDisk_eq four_pos]
    exact ⟨by simp, by simp⟩
  have hmem : value (c₂.run R.incoming) ∈ M := by
    rw [← hland, ← hF.tip]
    exact hF.maps h0D
  have h : HeldCut e.opp.sign Q_q P f₀ M (Set.range Rcv.η) (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ_y R.old t₀ R.incoming :=
    slot_held hcut hbank hF.cpt hMH hpast hs₀ h0t ht₁ hsm hq hland hmem fun u hu hm =>
      hgap u hu (image_mono (Icc_subset_Icc_right (min_le_left _ _)) hm)
  have ht₀ : t₀ < R.incoming := by
    by_contra hle
    exact hpast _ ⟨h0t, not_lt.1 hle⟩ hmem
  obtain ⟨hland', hre⟩ := slot_landing (k := k) (d := d) h hQ_hp
  have hl : ∀ z ∈ H, Φ_q (P z) = z := fun z hz => by
    rw [hP hz]; exact (hΦqInv_spec z hz).2
  have hΦ : DifferentiableOn ℂ Φ_q (P '' H) := by
    refine hΦq_d.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hP hz]; exact (hΦqInv_spec z hz).1
  have h4 : halfDisk 4 ⊆ closure (halfDisk 4) := subset_closure
  have hclr : ∀ z ∈ halfDisk 4, f₀ (F z) ∉ Set.range Rcv.η :=
    slot_miss hRc hRi hf₀_d hf₀_inj hclear haH hF.diff (hF.inj.mono h4) (hFint.mono_left h4)
      (interior_subset.trans hMH) hdis
  obtain ⟨hAm, G, c, hEq, hpos⟩ := slot_read_chart hF hMH hcut ⟨ht₀, ht₁⟩ h hl hΦ hf₀_d hclr
  have hm : -2 < d / lam k - 2 := by
    have h2 := div_pos hd (N4_3.lam_pos hk.1)
    linarith
  obtain ⟨α, hα, hα0r, hαv, hvalid⟩ := reflected_launch (word_one_ready e.opp hm) c.G_diff
    c.G_injOn_ball hpos c.G_zero c.G_H c.G_real c.G_mono
  have hα0 : α 0 = 0 := by simpa using hα0r 0 ⟨by norm_num, by norm_num⟩
  have hseg := slot_cap_stop hF (b := boundaryPassage k θ' c₂) (fun _ => rfl) hR rfl hE h c
    (Word.one e.opp 0 (d / lam k - 2)) α
  have hact := slot_active_read (k := k) hF hR hE hMW h c hα hα0 hw_eq hhq_eq
    (fun ζ hζ => (hΦqInv_spec ζ hζ).1) hΦqInv_d hΦqInv_l hf₀_d hf₀_inj hf₀_H hf₀_l hWH hP hang
    (Word.one e.opp 0 (d / lam k - 2))
  have hcap : N.middle.inside = hCap 2 := by
    change hCap (2 * 1) = hCap 2
    norm_num
  set L : Launch := Launch.mk (Word.one e.opp 0 (d / lam k - 2)) (pt ∘ G ∘ value) α with hL
  have hwall : L.wall 0 = 0 := by
    change (G 0).re = 0
    exact congrArg Complex.re c.G_zero
  have harg0 : ∀ x ∈ Ioo N.outer.l N.outer.r,
      Tendsto L.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0) := by
    intro x hx
    change x ∈ Ioo (-(3 * 1) : ℝ) (3 * 1) at hx
    have hx4 : x ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxb : (x : ℂ) ∈ Metric.ball (0 : ℂ) 4 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hx4
    have h1 := (hα.1.continuousAt (isOpen_ball.mem_nhds hxb)).tendsto
    rw [hα0r x hx4] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hN : N.valid := N6_3Nest.semiNest_valid one_pos
  refine ⟨L, hland', hre.symm, rfl, hvalid,
    matchesOn_id_of_normal hN rfl hvalid hwall harg0, c.G_diff,
    fun z hz => ⟨hAm hz, hEq hz⟩, hαv, Prod.ext hseg.symm ?_⟩
  change coordField (hCap 2) R.chart.f R.arg (chi k) (shift w (β * chi k)) = _
  rw [← cast_coordField hcap]
  exact congrArg (cast (congrArg Fld hcap)) hact

end IGBlueprint.Lib.N34_4
