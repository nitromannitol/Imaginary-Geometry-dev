import IGBlueprint.Lib.N11_4TgmStp
import IGBlueprint.Lib.N14_1FinTrcRfiTst

/-! # The closed levels near the two ends (node 11.4)

`capV J D a`: the closed level `a L` of the end of `J`, in the strip. `off_conn`: the half plane without one such set at each end is connected. `in_cap`: a compact set in the open
window `6L` lies in a closed one of smaller level. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tgm

variable {J : Junction} {D : ℝ}

def capV (J : Junction) (D a : ℝ) : Set Sph := dn J D ⁻¹' cap J a

theorem capV_closed (J : Junction) (D a : ℝ) : IsClosed (capV J D a) := (cap_closed J a).preimage (N17_2Rev.continuous_dilation (Real.exp_pos _))

theorem win_cap (J : Junction) (D a : ℝ) : N11_4Tgm.win J D a ⊆ capV J D a := fun _ hp => lev_cap J a (mem_win.1 hp)

theorem cap_win (hL : 0 < J.L) {a b : ℝ} (h : a < b) : capV J D a ⊆ N11_4Tgm.win J D b := fun _ hp => mem_win.2 (cap_lev hL h hp)

theorem in_cap (hL : 0 < J.L) {K : Set Sph} (hK : IsCompact K) (h : K ⊆ N11_4Tgm.win J D 6) : ∃ a, 5 ≤ a ∧ a < 6 ∧ K ⊆ capV J D a := by
  have : Nonempty (Ico (5 : ℝ) 6) := ⟨⟨5, le_rfl, by norm_num⟩⟩
  obtain ⟨a, ha⟩ := hK.elim_directed_cover (fun a : Ico (5 : ℝ) 6 => N11_4Tgm.win J D a) (fun a => win_open _ _ _) (fun p hp => by
      have h1 := (mem_lev J).1 (mem_win.1 (h hp))
      have h2 : Tendsto (fun a : ℝ => Real.exp (a * J.L)) (𝓝[<] 6) (𝓝 (Real.exp (6 * J.L))) :=
        ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).tendsto 6).mono_left nhdsWithin_le_nhds
      obtain ⟨a, h3, h4, h5⟩ := ((h2.eventually (lt_mem_nhds h1.2)).and (Ico_mem_nhdsLT (by norm_num : (5 : ℝ) < 6))).exists
      exact mem_iUnion.2 ⟨⟨a, h4, h5⟩, mem_win.2 ((mem_lev J).2 ⟨h1.1, h3⟩)⟩)
    (fun a b => (le_total a b).elim (fun h => ⟨b, win_mono hL h, Subset.rfl⟩) fun h => ⟨a, Subset.rfl, win_mono hL h⟩)
  exact ⟨a, a.2.1, a.2.2, ha.trans (win_cap _ _ _)⟩

theorem dn_log (J : Junction) (D : ℝ) (z : ℂ) : dn J D (logPoint z) = logPoint (z + ((-(J.e.sign * J.deep D) : ℝ) : ℂ)) := by
  show pt (((Real.exp _ : ℝ) : ℂ) * Complex.exp z) = pt (Complex.exp _)
  rw [Complex.ofReal_exp, ← Complex.exp_add, add_comm]

/-- The levels in the strip. -/
theorem cap_log (J : Junction) (D a : ℝ) : ∃ S : Set ℝ, S.OrdConnected ∧ ∀ z : ℂ, logPoint z ∉ capV J D a ↔ z.re ∈ S := by
  have ne : ∀ z : ℂ, logPoint z ≠ farPt J := fun z k => by
    unfold farPt at k
    cases h : J.e <;> rw [h] at k
    · exact OnePoint.coe_ne_infty _ k
    · have : exchange pole = pt 0 := N7_1C.exchange_pole
      exact Complex.exp_ne_zero z (OnePoint.coe_injective (k.trans this))
  have nv : ∀ w : ℂ, ‖value (logPoint w)‖ = Real.exp w.re := fun w => Complex.norm_exp w
  have key : ∀ z : ℂ, logPoint z ∉ capV J D a ↔ Real.exp (a * J.L) < rad J (dn J D (logPoint z)) := fun z => by
    show ¬ (_ ∧ _) ↔ _
    rw [dn_log]
    exact ⟨fun h => not_le.1 fun k => h ⟨ne _, k⟩, fun h k => (not_le.2 h) k.2⟩
  cases h : J.e with
  | bottom =>
    refine ⟨Ioi (a * J.L + J.e.sign * J.deep D), ordConnected_Ioi, fun z => ?_⟩
    rw [key, dn_log]
    have : rad J (logPoint (z + ((-(J.e.sign * J.deep D) : ℝ) : ℂ))) = Real.exp (z.re + -(J.e.sign * J.deep D)) := by
      unfold rad; rw [h]; show ‖value (logPoint _)‖ = _
      rw [nv, Complex.add_re, Complex.ofReal_re]
    rw [this, Real.exp_lt_exp, mem_Ioi]
    constructor <;> intro h <;> linarith
  | top =>
    refine ⟨Iio (-(a * J.L) + J.e.sign * J.deep D), ordConnected_Iio, fun z => ?_⟩
    rw [key, dn_log]
    have : rad J (logPoint (z + ((-(J.e.sign * J.deep D) : ℝ) : ℂ))) = Real.exp (-(z.re + -(J.e.sign * J.deep D))) := by
      unfold rad; rw [h]; show ‖value (exchange (logPoint _))‖ = _
      rw [show exchange (logPoint (z + ((-(End.top.sign * J.deep D) : ℝ) : ℂ))) = pt (-(Complex.exp (z + ((-(End.top.sign * J.deep D) : ℝ) : ℂ)))⁻¹) from
        N11_4F.exchange_pt (Complex.exp_ne_zero _)]
      show ‖-(_ : ℂ)⁻¹‖ = _
      rw [norm_neg, norm_inv, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Real.exp_neg]
    rw [this, Real.exp_lt_exp, mem_Iio]
    constructor <;> intro h <;> linarith

/-- **The half plane without the ends is connected.** -/
theorem off_conn (J₀ J₁ : Junction) (D₀ D₁ a b : ℝ) : IsPreconnected (half \ (capV J₀ D₀ a ∪ capV J₁ D₁ b)) := by
  obtain ⟨S, hS, h⟩ := cap_log J₀ D₀ a
  obtain ⟨S', hS', h'⟩ := cap_log J₁ D₁ b
  have e : half \ (capV J₀ D₀ a ∪ capV J₁ D₁ b) = logPoint '' (Complex.im ⁻¹' Ioo 0 Real.pi ∩ (Complex.re ⁻¹' S ∩ Complex.re ⁻¹' S')) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨z, z0, z1, rfl⟩ := N14_1FinTrc.half_log.1 h1
      exact ⟨z, ⟨⟨z0, z1⟩, (h z).1 fun k => h2 (Or.inl k), (h' z).1 fun k => h2 (Or.inr k)⟩, rfl⟩
    · rintro ⟨z, ⟨⟨z0, z1⟩, h1, h2⟩, rfl⟩
      exact ⟨N14_1FinTrc.half_log.2 ⟨z, z0, z1, rfl⟩, fun k => k.elim ((h z).2 h1) ((h' z).2 h2)⟩
  rw [e]
  have c1 : Convex ℝ (Complex.im ⁻¹' Ioo 0 Real.pi) := (convex_Ioo 0 Real.pi).linear_preimage Complex.imLm
  have c2 : ∀ {S : Set ℝ}, S.OrdConnected → Convex ℝ (Complex.re ⁻¹' S) := fun hS => (convex_iff_ordConnected.2 hS).linear_preimage Complex.reLm
  exact (c1.inter ((c2 hS).inter (c2 hS'))).isPreconnected.image _ (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn

end IGBlueprint.Lib.N11_4Tgc
