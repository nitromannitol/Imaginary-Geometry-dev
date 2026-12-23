import IGBlueprint.Lib.N72_6FinCarRep
import IGBlueprint.Lib.N72_6FinCarFld
import IGBlueprint.Lib.N72_6FinCarHdc
import IGBlueprint.Lib.N72_6FinCarWlk
import IGBlueprint.Lib.N72_5FinTas

/-!
# Node 72.6, `CarryStep`: the assembly

`tameCarryStep`: from one walk of `Clear` to the cells along the piece, for the walks which stay in the closed half-plane (`tameWalk`, see `N72_6FinCarRep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Car

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N66_1Fin (cp reoff Clk Sec tm ray_abs ray_mem cell_clk)
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N72_5Fin (SecantLift Calibrated passageField)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell} {s : Side} {α : ℝ → ℝ → ℝ}

theorem arc_of (h : shape p x Z) (s : Side) : Arc0 (Z s) := by
  obtain ⟨⟨-, hs, -⟩, hfin, ⟨hord, -, hcl, hhalf⟩, -⟩ := h
  have h1 : (Z s).run 1 = pole := (hord.1 s).2.2.trans hs
  refine ⟨(hord.1 s).1, (hord.1 s).2.1.trans hfin, fun z hz => hcl (Or.inr ?_), fun t ht e => ?_⟩
  · cases s
    · exact Or.inl hz
    · exact Or.inr hz
  · exact ht.2.ne ((hord.1 s).1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h1.symm))

/-- **The secants of the bank are those of the cell.** -/
theorem sec_of (hB : Arc0 (Z s)) (hα : SecantLift (Z s) α) (hg : d.grounded Z) : Sec Z d s α := by
  obtain ⟨a', ⟨h1, h2⟩, h3⟩ := hg.2.2 s
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ secantDomain (Ico 0 1) := ⟨⟨le_rfl, zero_lt_one⟩, Ioo_subset_Ico_self hh, hh.1⟩
  have h4 : α 0 (1 / 2) = a' 0 (1 / 2) := by
    obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (hα.1.2 _ h0) (h1.2 _ h0)
    dsimp only at hn
    have h5 := hα.2.1 hB.zero _ hh
    have h6 : a' 0 (1 / 2) ∈ Icc 0 π := by
      rw [h2 _ hh]
      exact ⟨Complex.arg_nonneg_iff.2 (N47_2FinLaw.cl_iff.1 (arc_cl hB (Ioo_subset_Ico_self hh))), Complex.arg_le_pi _⟩
    have h7 : n = 0 := int_zero (by
      have : (n : ℝ) * (2 * π) = α 0 (1 / 2) - a' 0 (1 / 2) := by rw [hn]; rfl
      rw [this, abs_lt]
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, Real.pi_lt_four])
    rw [h7] at hn
    simp at hn; linarith
  have h5 := N27_1Fin.lift_unique (N72_5Fin.sec_conv 0).isPreconnected hα.1.1 h1.1 (w := fun p => value ((Z s).run p.2) - value ((Z s).run p.1)) hα.1.2 h1.2 h0 h4
  intro t ht v hv y hy z hz e1 e2
  rw [← h3 t ht v hv y hy z hz e1 e2]
  exact h5 (t, v) ⟨ht, ⟨ht.1.trans hv.1.le, hv.2⟩, hv.1⟩

/-- The chart of the walk, projected to the disc, is one to one. -/
theorem proj_inj {f : SphereMap} {U : Region} (hf : ChordChart f U (f (pt 0)) (f pole)) (hU : U ⊆ half) (hi : InjOn coneProjection U) :
    InjOn (localCoord (coneProjection ∘ f)) H := by
  obtain ⟨h1, -, h3, h4⟩ := chart_facts hf hU
  have h5 : ∀ z ∈ H, coneProjection (f (pt z)) = pt (localCoord (coneProjection ∘ f) z) := fun z hz => by
    rw [proj_val h1 h3 hz, h1 z hz, cone_pt (ne0 (h3 hz))]
  intro z hz z' hz' e
  have h6 := hi (hf.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩) (hf.1.1.2.2.1.mapsTo ⟨z', hz', rfl⟩) ((h5 z hz).trans ((congrArg pt e).trans (h5 z' hz').symm))
  exact h4 hz hz' (congrArg value h6)

end Car

open Car
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N66_1Fin (tm ray_mem cell_clk)

/-- **From the walk to the cells**, for the walks in the closed half-plane. -/
theorem tameCarryStep : TameCarryStep := by
  intro p hp x Z h s l r hl hlr hr hcl
  obtain ⟨U, f, a, b, u, O, V, G, hf, hU, hUi, ha, -, -, -, -, -, hre, hO, hV, ⟨⟨g1, g2⟩, g3, g4⟩, hres, n, hn, hθ, c, hc, q, hq, w, hw, hRC, hsub, he, hcal⟩ := hcl
  set R := (Outward.result (dual p.K) b u G).state.past with hRd
  have hK : 4 < p.K := hp.1
  have hk : 0 < chi (dual p.K) := chi_pos (N47_2Fin.dual_flowing hK)
  have hB := arc_of h s
  have hq0 : 0 ≤ q := hc.1.trans hq.1
  have hfc : ContinuousOn f (R.part q w).trace := hf.1.2.mono (by
    rw [N15_1.trace_part R hq0 hw.1 hw.2]; rintro _ ⟨v, hv, rfl⟩; exact g4 ⟨v, ⟨hq0.trans hv.1, hv.2.trans hw.2⟩, rfl⟩)
  -- the walk moves
  have hR : R.Simple := by
    refine g1 ?_
    by_contra hn
    push Not at hn
    have h1 : f '' (R.part q w).trace = (Z s).run '' Icc l r := by
      rw [← N67_1Fin.trace_map' hfc, he, N15_1.trace_part _ hl.le hlr.le hr.le]
    have h2 : ∀ y ∈ (Z s).run '' Icc l r, y = f (R.run 0) := by
      rw [← h1, N15_1.trace_part R hq0 hw.1 hw.2]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [hn v ⟨hq0.trans hv.1, hv.2.trans hw.2⟩]
    exact hlr.ne (hB.simple ⟨hl.le, by linarith⟩ ⟨by linarith, hr.le⟩ ((h2 _ ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩).trans (h2 _ ⟨r, ⟨hlr.le, le_rfl⟩, rfl⟩).symm))
  obtain ⟨α, β, hα, hβ, t₀, ht₀, v₀, hv₀, e₀, hc₀⟩ := hcal
  obtain ⟨κ, T, k3, k4, k5, k6⟩ := trk_of hf hU ha hO hre hR g3 g4 hB hq0 hw.1 hw.2 hl hlr hr hsub he hβ hα
  have hz := zero_of (o₀ := -s.θ * chi (dual p.K)) hk T k5 ⟨hl.trans ht₀.1, ht₀.2.trans hr⟩ hv₀ e₀ hc₀
  obtain ⟨E, hE, hgood⟩ := g2 n hn s.θ (fun i hi => by rw [hθ i hi]; ring) c hc hRC hR β hβ
  refine ⟨κ '' (E ∩ Ioo q w), (hE.mono inter_subset_left).image _, fun C hC d hd y hy t ht htE e => ?_⟩
  obtain ⟨v, hv, rfl⟩ : t ∈ κ '' Ioo q w := intermediate_value_Ioo T.lt.le T.cont (by rwa [k3, k4])
  have hvE : v ∉ E := fun h => htE ⟨v, ⟨h, hv⟩, rfl⟩
  have Gs := cell_gst h hC hd.fits
  obtain ⟨φ, Q⟩ := cell_clk Gs s
  have hS := sec_of hB hα hd.ground
  have hκ : MapsTo κ (Ioo q w) (Ioo 0 1) := T.mem.mono_left Ioo_subset_Icc_self
  have hφ : κ v = φ |y| := hB.simple (Ioo_subset_Icc_self (hκ hv)) (Ioo_subset_Icc_self (Q.mem _ (ray_mem hy))) (e.trans (Q.at_ hy).symm)
  have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hq0.trans hv.1.le, hv.2.le.trans hw.2⟩
  obtain ⟨c1, c2, c3, -⟩ := chart_facts hf hU
  -- the open set which the half disc does not leave
  set P : Set ℝ := Icc 0 q ∪ Icc w 1 with hP
  have hO' : IsOpen (O ∩ (R.run '' P)ᶜ) := hO.inter ((isCompact_Icc.union isCompact_Icc).image (N17_2Window.continuous_run R)).isClosed.isOpen_compl
  have hP1 : P ⊆ Icc 0 1 := union_subset (Icc_subset_Icc le_rfl (hw.1.trans hw.2)) (Icc_subset_Icc (hq0.trans hw.1) le_rfl)
  have hvO : R.run v ∈ O ∩ (R.run '' P)ᶜ := by
    refine ⟨(k6 v hv).2, ?_⟩
    rintro ⟨o, ho, h1⟩
    have h2 := hR (hP1 ho) hv01 h1
    rcases ho with ho | ho
    · linarith [ho.2, hv.1]
    · linarith [ho.1, hv.2]
  obtain ⟨ρ, Ξ, L, A, τ, D⟩ := exists_hdc (φ := φ) hK (hz v hv) Gs hd.ground.1 Q hS hy hφ hO' hvO (k6 v hv).1
  have hρ := D.chart.pos
  have hVH : ∀ z, z ∈ points V ↔ pt z ∈ O ∧ z ∈ H := fun z => by
    constructor
    · intro hz
      have h1 : pt z ∈ O ∩ half := hV ▸ ⟨z, hz, rfl⟩
      obtain ⟨h2, z', h3, h4⟩ := h1
      exact ⟨h2, OnePoint.coe_injective h4 ▸ h3⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨z', h3, h4⟩ : pt z ∈ onSphere V := hV ▸ ⟨h1, z, h2, rfl⟩
      exact OnePoint.coe_injective h4 ▸ h3
  -- from the walk to the cell
  have back : ∀ r' ∈ Ioc 0 ρ, ∀ c, boundaryValue (coordField (hCap r') Ξ A (chi (dual p.K)) G) (Ioo (-r') r') c → boundaryValue (outC p d x) (Ioo (y - r') (y + r')) c :=
    fun r' hr' c hc => by
      have hm := half_mono hr'.2
      rw [field_cell (by linarith) h hC hd.fits hd.ground.2.1 c1 c2 c3 (proj_inj hf hU hUi) ha.1 (fun z hz => ((hVH z).1 hz).2) hres (D.chart.diff.mono hm)
        ((D.chart.inj.mono half_base).mono hm) (fun z hz => (hVH _).2 ⟨(D.off z (hm hz)).1, D.up (hm hz)⟩)
        ((((hd.ground.2.1.1.comp (by fun_prop) fun z hz => N66_1Fin.half_up hz).sub (ha.1.comp D.chart.diff.continuousOn D.up)).congr D.arg).mono hm)
        (fun z hz => D.img z (hm hz)) fun z hz => D.arg z (hm hz)] at hc
      exact back_cell hc
  have hvR : v ∈ Ioo c 1 := ⟨hq.1.trans_lt hv.1, hv.2.trans_le hw.2⟩
  obtain ⟨a1, a2⟩ := hgood v hvR hvE
  have e1 : d.f (realPt y) = f (R.run v) := e.symm.trans (k5 v (Ioo_subset_Icc_self hv))
  have hdich : R.run v ∈ half ∨ R.run v ∈ range realPt := by
    by_cases h1 : R.run v ∈ half
    · exact Or.inl h1
    · exact Or.inr ((N66_1Fin.front_real (k6 v hv).1).1 ⟨g4 ⟨v, hv01, rfl⟩, by rwa [N1_1.isOpen_half.interior_eq]⟩)
  constructor
  · intro hh
    have h1 : R.run v ∈ half := hdich.resolve_right fun ⟨o, ho⟩ => by
      have h2 := hre o (ho ▸ (k6 v hv).2)
      rw [ho, ← e1] at h2
      exact N64_4Fin.frontier_half_not hh h2
    obtain ⟨r', hr', h2⟩ := a1 h1 _ _ _ _ _ _ D.chart fun z hz => D.up hz
    have h3 := h2 0 ⟨by linarith [hr'.1], hr'.1⟩ (r' / 2) ⟨by linarith [hr'.1], by linarith [hr'.1]⟩ (by linarith [hr'.1])
    have h4 := D.height (r' / 2) ⟨by linarith [hr'.1], by linarith [hr'.1, hr'.2]⟩
    refine ⟨r', hr'.1, back r' hr' _ ?_⟩
    rw [← h4]; exact h3
  · intro hh hg
    have h1 : R.run v ∈ range realPt := hdich.resolve_left fun ⟨z, h2, h3⟩ => hh (by
      rw [e1, ← h3]; exact hU (hf.1.1.2.2.1.mapsTo ⟨z, h2, rfl⟩))
    -- a line piece of the walk is traced by the cell
    have h2 : v ∉ interior {o | R.run o ∈ range realPt} := fun hvi => hg (by
      have h3 : ContinuousAt τ 0 := D.chart.time.continuousAt (Ioo_mem_nhds (by linarith) hρ)
      have h4 : ∀ᶠ z in 𝓝 (0 : ℝ), R.run (τ z) ∈ range realPt := h3.eventually (by rw [D.chart.at_]; exact mem_interior_iff_mem_nhds.1 hvi)
      have h5 : Tendsto (fun z : ℝ => z - y) (𝓝 y) (𝓝 0) := by
        have : Tendsto (fun z : ℝ => z - y) (𝓝 y) (𝓝 (y - y)) := (continuous_id.sub continuous_const).tendsto y
        rwa [sub_self] at this
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [h5.eventually h4, h5.eventually (Ioo_mem_nhds (show -ρ < 0 by linarith) hρ)] with z h6 h7
      obtain ⟨h8, h9⟩ := D.time _ h7
      have h7' : z - y ∈ Ioo (-|y|) |y| := ⟨by linarith [h7.1, D.le], h7.2.trans_le D.le⟩
      have h10 : d.f (realPt z) = f (R.run (τ (z - y))) := by
        rw [← k5 _ (Ioo_subset_Icc_self h8), h9, Q.run' hy h7', ← Complex.ofReal_add, add_sub_cancel]; rfl
      obtain ⟨o, ho⟩ := h6
      have h11 : d.f (realPt z) ∈ frontier half := by
        rw [h10, ← ho]; exact hre o (ho ▸ (k6 _ h8).2)
      show coneProjection (d.f (realPt z)) ∈ frontier disc
      refine (dich h11.1 fun e0 => ?_).resolve_left fun h12 => N64_4Fin.frontier_half_not h12 h11
      rw [h10, ← k5 _ (Ioo_subset_Icc_self h8), ← hB.zero] at e0
      exact (hκ h8).1.ne' (hB.simple (Ioo_subset_Icc_self (hκ h8)) ⟨le_rfl, zero_le_one⟩ e0))
    have DD := D.disc Gs hd.ground.2.1 c2 ha hκ (fun o ho => k5 o (Ioo_subset_Icc_self ho)) fun o ho hoq h3 => h3.2 ⟨o, by
      rcases le_or_gt o q with h4 | h4
      · exact Or.inl ⟨ho.1, h4⟩
      · exact Or.inr ⟨not_lt.1 fun h5 => hoq ⟨h4, h5⟩, ho.2⟩, rfl⟩
    obtain ⟨c', r', hr', h3⟩ := a2 h1 h2 _ _ _ _ _ DD
    exact ⟨c', r', hr'.1, back r' hr' c' h3⟩

/-- **`ReadStep`** from the two other pieces and the shape and clearness of the banks. -/
theorem readStep_of_walk_gen (hW : WalkStep) (hG : GenStep) (hS : ∀ p, N72_3Fin.Fit p → ∀ᵐ x ∂markedLaw p, shape p x (banks p x))
    (hQ : ∀ p, N72_3Fin.Fit p → ClearAt p) : ReadStep := readStep_of_tame hW tameCarryStep hG hS hQ

end IGBlueprint.Lib.N72_6Fin
