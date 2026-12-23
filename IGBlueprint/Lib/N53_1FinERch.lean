import IGBlueprint.Lib.N53_1FinEPas
import IGBlueprint.Lib.N53_1FinCCha

/-!
# Node 53.1, `EraseStep`: the component of zero decreases strictly along the strip path

`rest_in`: the open rest of the current cell is in the component of zero (from `chain`, the passage through the later cells). `zc_strict`: so this component
is another one at each later time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N36_2Fin (Past Prj isClosed_past Sv)
open IGBlueprint.Lib.N29_5Fin (packed_eq pk_injective)

variable {p : Seed} {d : Walls} {T : Set Lens} {B B' : Lens → Curve} {φ ψ : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {q : Lens → ℝ → ℝ} {l : Lens} {ζ : Sph}

/-- The logarithm of the physical point of a cell. -/
def lf (l : Lens) (ζ : Sph) : ℂ := unpack (l.chart (exchange ζ))

theorem lf_cont (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S) (hl : l ∈ T) : ContinuousOn (lf l) (closure half) :=
  (lens_cont (R.inc l hl).1 (R.cpt l hl)).comp N17_2Rev.continuous_exchange.continuousOn fun _ h => exch_closure h

theorem lf_inj (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S) (hl : l ∈ T) : InjOn (lf l) (closure half) := by
  intro x hx y hy e
  have h1 := (lens_point (R.inc l hl).1 (R.cpt l hl) (exch_closure hx)).1
  have h2 := (lens_point (R.inc l hl).1 (R.cpt l hl) (exch_closure hy)).1
  have h3 : l.chart (exchange x) = l.chart (exchange y) := by
    rw [← h1, ← h2]; exact congrArg packed e
  have h4 := (R.inc l hl).1.2.2.2.1.injOn (exch_closure hx) (exch_closure hy) h3
  rw [← N3_2.exchange_exchange x, h4, N3_2.exchange_exchange]

theorem lf_half {w : ℂ} (hw : w ∈ H) : lf l (pt w) = l.liftMap (-w⁻¹) := by
  unfold lf; rw [(exch_H hw).2]; rfl

/-- **The open rest of the current cell is in the component of zero.** -/
theorem rest_in (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S) (hl : l ∈ T) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1)
    (hζ : ζ ∈ Sv (Past (B l) r) pole) : im l ζ ∈ Zc (Phy S (φ l r)) := by
  have hrI := Ico_subset_Icc_self hr
  have ok := lens_ok R.str.la R.str.lc (R.inc l hl)
  have hb := R.ch l hl
  have hcl : IsClosed (Past (B l) r) := isClosed_past _ _
  have hpo : pole ∉ Past (B l) r := by
    rintro ⟨t, ht, e⟩; exact hb.fn' t ⟨ht.1, ht.2.trans_lt hr.2⟩ e
  have hC := N36_2Fin.exists_cell hcl N1_1.pole_mem_closure_half hpo
  have hs : Sv (Past (B l) r) pole ⊆ half := fun y hy => (sv_off hy).1
  -- the lifted rest
  set V : Set ℂ := lf l '' Sv (Past (B l) r) pole with hV
  have hVd : V ⊆ points l.dom := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hs hy
    rw [lf_half hw]; exact ok.maps (exch_H hw).1
  have hVc : IsPreconnected V := hC.conn.image _ ((lf_cont R hl).mono (hs.trans subset_closure))
  have hVE : V ⊆ Off2 S (φ l r) := fun w hw => by
    obtain ⟨g1, g2⟩ := Run.dom_gap R hl (hVd hw)
    refine gap_off R g1 g2 ?_
    rintro ⟨s, hsr, e⟩
    obtain ⟨v, hv, rfl⟩ := Run.time_lens R hl (e ▸ hVd hw : S s ∈ points l.dom)
    have hvI := Ioo_subset_Icc_self hv
    have hvr : v ≤ r := ((R.mono l hl).le_iff_le hvI hrI).1 hsr
    obtain ⟨y, hy, rfl⟩ := hw
    have h1 : lf l ((B l).run v) = lf l y := (R.path l hl v hvI).symm.trans e
    have h2 := lf_inj R hl (hb.sub ⟨v, hvI, rfl⟩) (subset_closure (hs hy)) h1
    exact (sv_off hy).2 ⟨v, ⟨hvI.1, hvr⟩, h2⟩
  have e1 : S (φ l 1) = lf l pole := by
    rw [R.path l hl 1 i1]; show lf l ((B l).run 1) = _; rw [hb.fn]
  have hVn : ∃ N ∈ 𝓝 (S (φ l 1)), N ∩ points l.dom ⊆ V := by
    obtain ⟨N₀, k1, k2, k3⟩ := hC.near
    have hK : IsClosed (lf l '' (closure half \ N₀)) :=
      ((isClosed_closure.sdiff k1).isCompact.image_of_continuousOn ((lf_cont R hl).mono sdiff_subset)).isClosed
    refine ⟨_, hK.isOpen_compl.mem_nhds ?_, ?_⟩
    · rw [e1]; rintro ⟨y, hy, e⟩
      have := lf_inj R hl hy.1 N1_1.pole_mem_closure_half e
      exact hy.2 (this ▸ k2)
    · rintro w ⟨hw, hw'⟩
      obtain ⟨u, hu, rfl⟩ := ok.surj hw'
      have hu' := exch_H hu
      have e2 : lf l (pt (-u⁻¹)) = l.liftMap u := by rw [lf_half hu'.1]; congr 1; rw [inv_neg, inv_inv, neg_neg]
      have hh : pt (-u⁻¹) ∈ half := ⟨_, hu'.1, rfl⟩
      refine ⟨pt (-u⁻¹), k3 ⟨?_, hh⟩, e2⟩
      by_contra hn
      exact hw ⟨_, ⟨subset_closure hh, hn⟩, e2⟩
  -- the past is bounded on the left
  obtain ⟨M, hM⟩ : ∃ M, ∀ s ≤ φ l r, M ≤ (S s).re := by
    obtain ⟨m, hm⟩ := (R.top.eventually_ge_atTop 0).exists_forall_of_atBot
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := m) (b := φ l r)).image (Complex.continuous_re.comp R.cS)).bddBelow
    refine ⟨min 0 M, fun s hs => ?_⟩
    rcases le_total s m with h | h
    · exact (min_le_left _ _).trans (hm s h)
    · exact (min_le_right _ _).trans (hM ⟨s, ⟨h, hs⟩, rfl⟩)
  have hx : lf l ζ ∈ V := ⟨ζ, hζ, rfl⟩
  have key := chain R hl (R.mono l hl hrI i1 hr.2) hVc hVE hVn hM hx (y := ((M - 1 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)
  -- the physical images
  set P := Phy S (φ l r) with hP
  have hE : ∀ w ∈ Off2 S (φ l r), pt (Complex.exp w) ∈ Pᶜ := by
    rintro w hw (h | ⟨s, hs, h⟩)
    · exact OnePoint.coe_ne_infty _ h
    · obtain ⟨j, hj⟩ := N29_5Fin.exp_eq_deck (OnePoint.coe_injective h).symm
      exact hw j ⟨_, ⟨s, hs, rfl⟩, hj.symm⟩
  have hc : Continuous fun w : ℂ => pt (Complex.exp w) := OnePoint.continuous_coe.comp Complex.continuous_exp
  have hball : pt '' Metric.ball 0 (Real.exp M) ⊆ Pᶜ := by
    rintro _ ⟨w, hw, rfl⟩ (h | ⟨s, hs, h⟩)
    · exact OnePoint.coe_ne_infty _ h
    · have h1 : Complex.exp (S s) = w := OnePoint.coe_injective h
      rw [mem_ball_zero_iff, ← h1, Complex.norm_exp] at hw
      exact absurd (Real.exp_lt_exp.1 hw) (not_lt.2 (hM s hs))
  have h1 : pt (Complex.exp ((M - 1 : ℝ) : ℂ)) ∈ Zc P := by
    refine ((convex_ball (0:ℂ) (Real.exp M)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      ⟨0, Metric.mem_ball_self (Real.exp_pos _), rfl⟩ hball ⟨_, ?_, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_exp, Complex.ofReal_re]; exact Real.exp_lt_exp.2 (by linarith)
  have h2 : (fun w : ℂ => pt (Complex.exp w)) '' connectedComponentIn (Off2 S (φ l r)) (lf l ζ) ⊆
      connectedComponentIn Pᶜ (pt (Complex.exp ((M - 1 : ℝ) : ℂ))) :=
    (isPreconnected_connectedComponentIn.image _ hc.continuousOn).subset_connectedComponentIn ⟨_, key, rfl⟩ (by
      rintro _ ⟨w, hw, rfl⟩; exact hE w (connectedComponentIn_subset _ _ hw))
  have h3 := h2 ⟨lf l ζ, mem_connectedComponentIn (hVE hx), rfl⟩
  rw [← connectedComponentIn_eq (show _ ∈ connectedComponentIn Pᶜ (pt 0) from h1)] at h3
  exact h3

namespace Era

variable (H : Era p d T B B' φ ψ S S' q)
include H

/-- Strict decrease inside one cell. -/
theorem zc_cell (hl : l ∈ T) {r r' : ℝ} (hr : 0 ≤ r) (h : r < r') (hr' : r' ≤ 1) : Zc (Phy S' (ψ l r)) ≠ Zc (Phy S' (ψ l r')) := by
  intro e
  have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hr, h.le.trans hr'⟩
  have hrI' : r' ∈ Icc (0:ℝ) 1 := ⟨hr.trans h.le, hr'⟩
  have hb := H.two.ch l hl
  obtain ⟨s, hs, e1⟩ := (H.img l hl).symm ▸ hrI
  obtain ⟨s', hs', e2⟩ := (H.img l hl).symm ▸ hrI'
  have h1 : Sv (Past (B' l) r) pole ≠ Sv (Past (B' l) r') pole := by
    rw [← e1, ← e2, ← (H.prj l hl).sv s hs, ← (H.prj l hl).sv s' hs']
    exact fun h2 => h.ne (e1.symm.trans ((((H.prj l hl).inj s hs s' hs').2 h2).trans e2))
  have h2 : Sv (Past (B' l) r') pole ⊆ Sv (Past (B' l) r) pole :=
    N36_2Fin.sv_anti (isClosed_past _ _) (isClosed_past _ _) (N36_2Fin.past_mono _ h.le) N1_1.pole_mem_closure_half
  obtain ⟨ζ, k1, k2⟩ := not_subset.1 fun h3 => h1 (h3.antisymm h2)
  have h3 : im l ζ ∈ Zc (Phy S' (ψ l r')) := e ▸ rest_in H.two hl ⟨hr, h.trans_le hr'⟩ k1
  have hE : im l '' Past (B' l) r' ⊆ Phy S' (ψ l r') := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hr'⟩
    exact .inr ⟨ψ l t, (H.two.mono l hl).monotoneOn htI hrI' ht.2, im_run H.two hl htI⟩
  by_cases hn : ζ ∈ Past (B' l) r'
  · exact zc_sub _ h3 (hE ⟨ζ, hn, rfl⟩)
  · obtain ⟨D, g1, -, g3, g4, -, g6⟩ := pocket hb hrI' (sv_off k1).1 hn k2
    exact disjoint_left.1 (cut_phys H.two H.inj hl g1 g4 g6 hE) ⟨_, g3, rfl⟩ h3

/-- **The component of zero decreases strictly.** -/
theorem zc_strict {x y : ℝ} (h : x < y) : Zc (Phy S' x) ≠ Zc (Phy S' y) := by
  intro e
  have anti : ∀ {x y : ℝ}, x ≤ y → Zc (Phy S' y) ⊆ Zc (Phy S' x) := fun {x y} h =>
    zc_anti (insert_subset_insert (image_mono (Iic_subset_Iic.2 h))) (zero_off S' y)
  obtain ⟨l, hl, _, h1, r, hr, rfl⟩ := H.two.dens x y h
  have hc := ((H.two.cont l hl).mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2)
  obtain ⟨a, b, hab, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem (hc.preimage_mem_nhds (Iio_mem_nhds h1.2)) (Ioo_mem_nhds hr.1 hr.2))
  obtain ⟨r', g1, g2⟩ := exists_between hab.2
  obtain ⟨h3, h4⟩ := h2 ⟨hab.1.trans g1, g2⟩
  have h5 : ψ l r < ψ l r' := H.two.mono l hl (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self h4) g1
  refine H.zc_cell hl hr.1.le g1 h4.2.le (Subset.antisymm ?_ (anti h5.le))
  exact (anti h1.1.le).trans (e.subset.trans (anti (le_of_lt h3)))

end Era

end IGBlueprint.Lib.N53_1Fin
