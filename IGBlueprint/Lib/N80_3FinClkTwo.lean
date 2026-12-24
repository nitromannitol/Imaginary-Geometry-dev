import IGBlueprint.Lib.N80_3FinClkCmp

/-!
# Node 80.3: the strip of the larger hull in the strip of the smaller one

`I`, `J` are cuts with the same outer data and `J.fill ⊇ I.fill`. `rg I p` is the ring coordinate of `p` for `I`.
`inclusion`: a holomorphic map `Φ` of the strip of `J` into the strip of `I` which commutes with the period and with the readings, and whose
flip is as in the edge lemma. So `J.modulus ≤ I.modulus`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Clk

open N77_4Cht (openStrip Equiv' cont_pt inv_cont inv_mem)
open Edg

local notation "per" => N77_4Cht.period

/-- The ring coordinate. -/
def rg (I : AnnularCut) (p : ℂ) : ℂ := value (InverseOn I.map (pt '' AnnularCut.ring I.modulus) (pt p))

section One

variable {I : AnnularCut} (hI : I.marked)
include hI

theorem rg_spec {p : ℂ} (hp : pt p ∈ I.region) : rg I p ∈ AnnularCut.ring I.modulus ∧ I.map (pt (rg I p)) = pt p := by
  have h : InverseOn I.map (pt '' AnnularCut.ring I.modulus) (pt p) ∈ pt '' AnnularCut.ring I.modulus ∧
      I.map (InverseOn I.map (pt '' AnnularCut.ring I.modulus) (pt p)) = pt p :=
    Classical.epsilon_spec (p := fun x => x ∈ pt '' AnnularCut.ring I.modulus ∧ I.map x = pt p) ((ext_map hI).1.2.2.1.surjOn hp)
  obtain ⟨⟨u, hu, e1⟩, h2⟩ := h
  have e2 : rg I p = u := by unfold rg; rw [← e1]; rfl
  rw [e2, e1]; exact ⟨hu, h2⟩

omit hI in
theorem isOpen_ring (s : ℝ) : IsOpen (AnnularCut.ring s) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem pt_map {z : ℂ} (hz : z ∈ AnnularCut.ring I.modulus) : pt (localCoord I.map z) = I.map (pt z) ∧ I.map (pt z) ∈ I.region := by
  have h1 : I.map (pt z) ∈ I.region := (ext_map hI).1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  exact ⟨value_ne (region_ne_pole hI.1 h1.1), h1⟩

theorem dif_rg : DifferentiableOn ℂ (rg I) {p | pt p ∈ I.region} := by
  have hb := (ext_map hI).1.2.2.1
  have hi : InjOn (localCoord I.map) (AnnularCut.ring I.modulus) := fun z hz z' hz' h => by
    have := congrArg pt h
    rw [(pt_map hI hz).1, (pt_map hI hz').1] at this
    exact OnePoint.coe_injective (hb.injOn ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ this)
  have hd : DifferentiableOn ℂ (localCoord I.map) (AnnularCut.ring I.modulus) := fun z hz =>
    ((ext_map hI).1.2.2.2.2 z ⟨z, hz, rfl⟩ (region_ne_pole hI.1 (pt_map hI hz).2.1)).differentiableWithinAt
  have hl : ∀ z ∈ AnnularCut.ring I.modulus, rg I (localCoord I.map z) = z := fun z hz => by
    have h1 := rg_spec hI (p := localCoord I.map z) (by rw [(pt_map hI hz).1]; exact (pt_map hI hz).2)
    refine hi h1.1 hz ?_
    show value (I.map (pt (rg I _))) = _
    rw [h1.2]; rfl
  refine (SmallGammaGeodesics.CC.differentiableOn_leftInv (isOpen_ring _) hd hi hl).mono fun p hp => ?_
  refine ⟨rg I p, (rg_spec hI hp).1, ?_⟩
  show value (I.map (pt (rg I p))) = p
  rw [(rg_spec hI hp).2]; rfl

/-- The part of the outer region which lies in the fill or has ring coordinate of modulus at most `r < 1` stays away from the outer edge. -/
theorem inner_disk {r : ℝ} (hr : r < 1) : ∃ ρ < 1, ∀ p : ℂ, pt p ∈ I.region → ‖rg I p‖ ≤ r →
    ‖localCoord (InverseOn I.outer.diskChart disc) p‖ ≤ ρ := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  set T : Set ℂ := {z | Real.exp (-I.modulus) ≤ ‖z‖ ∧ ‖z‖ ≤ r} with hT
  have hTc : IsCompact T := by
    refine (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
    exact mem_closedBall_zero_iff.2 hz.2
  have hTcases : ∀ z ∈ T, z ∈ AnnularCut.ring I.modulus ∨ ∃ y : ℝ, z = exp ((y : ℂ) * Complex.I - (I.modulus : ℂ)) := by
    rintro z ⟨h1, h2⟩
    rcases h1.lt_or_eq with h | h
    · exact Or.inl ⟨h, h2.trans_lt hr⟩
    · refine Or.inr ⟨z.arg, ?_⟩
      have := norm_mul_exp_arg_mul_I z
      rw [← h] at this
      have e : ((Real.exp (-I.modulus) : ℝ) : ℂ) = exp (-(I.modulus : ℂ)) := by push_cast; rfl
      rw [sub_eq_add_neg, exp_add, mul_comm, ← e]
      exact this.symm
  have hsub : pt '' T ⊆ closure (pt '' AnnularCut.ring I.modulus) := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hTcases z hz with h | ⟨y, rfl⟩
    · exact subset_closure ⟨z, h, rfl⟩
    · exact closure_ring hI y
  have hC : IsCompact (I.map '' (pt '' T)) := (hTc.image cont_pt).image_of_continuousOn ((ext_map hI).2.mono hsub)
  have hCr : I.map '' (pt '' T) ⊆ I.outer.region := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rcases hTcases z hz with h | ⟨y, rfl⟩
    · exact (pt_map hI h).2.1
    · exact hI.2.1 (edge_fill hI y)
  have hD : IsCompact ((InverseOn I.outer.diskChart disc) '' (I.map '' (pt '' T))) :=
    hC.image_of_continuousOn ((inv_cont (ext_disk hI.1)).mono hCr)
  have hN : ContinuousOn (fun x : Sph => ‖value x‖) disc := by
    rintro _ ⟨z, -, rfl⟩
    exact (continuous_norm.continuousAt.comp (N74_1Full.continuousAt_value' z)).continuousWithinAt
  have hDs : (InverseOn I.outer.diskChart disc) '' (I.map '' (pt '' T)) ⊆ disc := by
    rintro _ ⟨x, hx, rfl⟩
    exact (inv_mem (ext_disk hI.1) (hCr hx)).1
  rcases (InverseOn I.outer.diskChart disc '' (I.map '' (pt '' T))).eq_empty_or_nonempty with h0 | h0
  · refine ⟨0, one_pos, fun p hp hpr => ?_⟩
    have h1 := rg_spec hI hp
    have h2 : InverseOn I.outer.diskChart disc (I.map (pt (rg I p))) ∈ InverseOn I.outer.diskChart disc '' (I.map '' (pt '' T)) :=
      ⟨_, ⟨_, ⟨rg I p, ⟨h1.1.1.le, hpr⟩, rfl⟩, rfl⟩, rfl⟩
    rw [h0] at h2
    exact absurd h2 (notMem_empty _)
  · obtain ⟨x, hx, hmax⟩ := hD.exists_isMaxOn h0 (hN.mono hDs)
    obtain ⟨u, hu, e1⟩ := hDs hx
    refine ⟨‖value x‖, by rw [← e1]; exact mem_ball_zero_iff.1 hu, fun p hp hpr => ?_⟩
    have h1 := rg_spec hI hp
    have h2 := hmax (a := InverseOn I.outer.diskChart disc (I.map (pt (rg I p)))) ⟨_, ⟨_, ⟨rg I p, ⟨h1.1.1.le, hpr⟩, rfl⟩, rfl⟩, rfl⟩
    rw [h1.2] at h2
    exact h2

end One

/-- **The strip of the larger hull in the strip of the smaller one.** -/
theorem inclusion {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (ho : I.outer = J.outer) (hK : I.fill ⊆ J.fill) (hm : 1 ≤ J.modulus) :
    ∃ Ψ : ℂ → ℂ, Uni J.modulus Ψ ∧ ∀ w ∈ openStrip J.modulus, (I.modulus : ℂ) - Ψ (J.modulus - w) ∈ openStrip I.modulus ∧
      I.logPoint ((I.modulus : ℂ) - Ψ (J.modulus - w)) = J.logPoint w := by
  have hreg : ∀ w ∈ openStrip J.modulus, pt (Pl J w) ∈ I.region := fun w hw => by
    have := (pt_Pl hJ hw).2
    exact ⟨by rw [ho]; exact this.1, fun h => this.2 (hK h)⟩
  have hex : ∃ Ψ : ℂ → ℂ, Uni J.modulus Ψ ∧ ∀ w ∈ openStrip J.modulus, exp (-Ψ w) = rg I (Pl J (J.modulus - w)) := by
    refine exists_uni hm (h := fun w => rg I (Pl J (J.modulus - w))) ?_ ?_ ?_ ?_ ?_
    · exact ((dif_rg hI).comp (dif_Pl hJ) hreg).comp (by fun_prop) fun w hw => flip_mem hw
    · intro w _
      have e : (J.modulus : ℂ) - w = (J.modulus - (w + per)) + per := by ring
      show rg I (Pl J _) = rg I (Pl J _)
      rw [e, Pl_per]
    · intro w hw w' hw' h
      have h1 := (rg_spec hI (hreg _ (flip_mem hw))).2
      have h2 := (rg_spec hI (hreg _ (flip_mem hw'))).2
      have h3 : pt (Pl J (J.modulus - w)) = pt (Pl J (J.modulus - w')) := by rw [← h1, ← h2]; exact congrArg (fun z => I.map (pt z)) h
      obtain ⟨k, hk⟩ := sep_Pl hJ (flip_mem hw) (flip_mem hw') (OnePoint.coe_injective h3)
      refine ⟨-k, ?_⟩
      push_cast
      linear_combination -hk
    · intro w hw
      have h1 := (rg_spec hI (hreg _ (flip_mem hw))).1
      exact ⟨norm_pos_iff.1 ((Real.exp_pos _).trans h1.1), h1.2⟩
    · intro y
      refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
      · obtain ⟨ρ, hρ, hb⟩ := inner_disk hI hr
        obtain ⟨a, ha⟩ := diskLog_edge hJ (-y)
        have h1 := (ha.comp (flip_tendsto y)).norm
        rw [show ‖cis a‖ = 1 from norm_exp_ofReal_mul_I a] at h1
        filter_upwards [h1.eventually (lt_mem_nhds hρ), self_mem_nhdsWithin] with w hw hw'
        by_contra hc
        have h2 := hb _ (hreg _ (flip_mem hw')) (not_lt.1 hc)
        rw [ho] at h2
        exact absurd h2 (not_le.2 hw)
      · filter_upwards [self_mem_nhdsWithin] with w hw using (rg_spec hI (hreg _ (flip_mem hw))).1.2.trans hr
  obtain ⟨Ψ, hΨ, hΨe⟩ := hex
  have hre : ∀ w ∈ openStrip J.modulus, (I.modulus : ℂ) - Ψ (J.modulus - w) ∈ openStrip I.modulus := fun w hw => by
    have h1 := hΨ.pos _ (flip_mem hw)
    have h2 := (rg_spec hI (hreg w hw)).1.1
    have h3 := hΨe _ (flip_mem hw)
    simp only [show (J.modulus : ℂ) - (J.modulus - w) = w by ring] at h3
    rw [← h3, norm_exp, Real.exp_lt_exp, neg_re] at h2
    rw [mem_strip]; simp only [sub_re, ofReal_re]
    constructor <;> linarith
  refine ⟨Ψ, hΨ, fun w hw => ⟨hre w hw, ?_⟩⟩
  have h3 := hΨe _ (flip_mem hw)
  simp only [show (J.modulus : ℂ) - (J.modulus - w) = w by ring] at h3
  unfold AnnularCut.logPoint
  rw [show (I.modulus : ℂ) - Ψ (J.modulus - w) - I.modulus = -Ψ (J.modulus - w) by ring, h3, (rg_spec hI (hreg w hw)).2, (pt_Pl hJ hw).1]
  rfl

/-- The smaller hull has the larger modulus. -/
theorem modulus_le {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (ho : I.outer = J.outer) (hK : I.fill ⊆ J.fill) (hm : 1 ≤ J.modulus) :
    J.modulus ≤ I.modulus := by
  obtain ⟨Ψ, hΨ, h1⟩ := inclusion hI hJ ho hK hm
  by_contra hc
  have hI0 : 0 < I.modulus := hI.2.2.2.1
  have hx : I.modulus ∈ Ioo 0 J.modulus := ⟨hI0, not_le.1 hc⟩
  set x := (I.modulus + J.modulus) / 2 with hxd
  have hx' : x ∈ Ioo 0 J.modulus := by rw [hxd]; constructor <;> linarith [not_le.1 hc]
  have h2 := N77_4Cht.mean_le (c := I.modulus) hΨ.dif.continuousOn (strip_line hx') fun z hz => by
    have h3 := (mem_strip.1 (h1 _ (flip_mem (strip_line hx' z hz))).1).1
    rw [show (J.modulus : ℂ) - (J.modulus - z) = z by ring, sub_re, ofReal_re] at h3
    linarith
  rw [hΨ.mean_eq hm hx'] at h2
  have := le_of_mul_le_mul_left h2 Real.two_pi_pos
  linarith [not_le.1 hc]

end IGBlueprint.Lib.N80_3Fin.Clk
