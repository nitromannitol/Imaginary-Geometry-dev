import IGBlueprint.Lib.N63_1FinCel
import IGBlueprint.Lib.N63_1FinUms
import IGBlueprint.Lib.N40_4FinQLoc

/-!
# Node 63.1: the arcs of a clean host follow the rays of the plane

`cut_ch`: at the swallowing time of the label the chart `toV` of the cut is the chart of the stage. `host_cvd`: the interior stretches of the final arc
of a side, in the plane, are pieces of the rays of the list with the same side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj Lnk fw vis Fit fld trv)

/-- **The chart of the cut of a clean host.** -/
theorem _root_.IGBlueprint.Lib.N63_1Fin.cut_ch {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} {Q : ℝ → ℝ} {θ : unitInterval → ℝ}
    (M : Mk d q L R a b) (hc : d.clean) (S : Site d) (B : Blo d Q θ) (G : Stg d.K d.v) (V : ∃ A₀, Rv A₀ (pairedFill d.K d.v))
    (hf : (pairedFill d.K d.v).fillsBefore half pole) :
    ∃ T₀ : ℝ≥0, 0 < T₀ ∧ swE d.qV (criticalStage d.K d.v) = T₀ ∧ EqOn (toV d) ((criticalStage d.K d.v).zipChart T₀) (closure half) := by
  obtain ⟨s, C⟩ := cfg_of M hc S B
  obtain ⟨r₁, T⟩ := tip_of B C
  obtain ⟨A₀, V⟩ := V
  have hqV : d.qV ∈ H := by
    obtain ⟨g1, g2⟩ := chart_mem S.walls.1.1 (show d.z ∈ points (d.V.window d.u) by
      rw [N34_5FinPrj.points_window]; exact ⟨d.z - d.u, S.z_mem, sub_add_cancel _ _⟩)
    have h1 : ∃ x, x ∈ half ∧ d.inV x = pt d.z := ⟨_, exch_half g1, by
      show d.V.chartAt d.u (exchange (exchange _)) = _
      rw [N3_2.exchange_exchange]; exact g2⟩
    obtain ⟨⟨w, hw, e⟩, -⟩ := Classical.epsilon_spec h1
    show value (InverseOn d.inV half (pt d.z)) ∈ H
    rw [show InverseOn d.inV half (pt d.z) = pt w from e.symm]; exact hw
  obtain ⟨t1, t2⟩ := V.time hqV
  obtain ⟨T₀, F, e1, -⟩ := ident G.good G.path B.cho.prj V.pole hf hqV t1 t2 S.bdd
  have et : d.τ = T₀ := F.cap
  have ed : driver d = (criticalStage d.K d.v).W T₀ := by unfold driver; rw [et]; rfl
  refine ⟨T₀, F.pos, e1, ?_⟩
  unfold toV; rw [ed]; exact F.chartC

end IGBlueprint.Lib.N50_2Fin

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Inp Rays Cln Every hst lst swE)
open IGBlueprint.Host (toV)
open IGBlueprint.Lib.N43_1Fin (ratW ratW_basis Pair)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N28_4Fin (plaw sd)
open IGBlueprint.Lib.N36_2Fin (Fit)

/-- The branch of the turned walls. -/
theorem flp_branch (z : ℂ) (L R L' R' : Ray) (e : Side) (h : N34_5Fin.wls L' R' = N36_2Fin.flp (N34_5Fin.wls L R)) :
    planeBranch z (e.select L' R') = planeBranch z (e.select R L) := by
  cases e with
  | left =>
    show planeBranch z (N34_5Fin.wls L' R').1 = planeBranch z R
    rw [h]; rfl
  | right =>
    show planeBranch z (N34_5Fin.wls L' R').2 = planeBranch z L
    rw [h]; rfl

/-- **The arcs of a clean host.** -/
theorem host_cvd (I : Inp) : Every fun d => ∀ s, Cvd (finalArc d s) (outD d) fun i => d.b.arm i s := by
  intro K z L R hK hR
  have hk := dual_flow hK
  have hv := (I.h483 K hK).1
  have hw := ratW_basis (univ : Set ℂ)
  have hq : denseList ⊤ z := ⟨subset_univ _, fun v _ => hR.dense v⟩
  have hcode : ∀ᵐ h ∂plaw (sd (dual K)), ∀ m l, z m ∈ points (ratW (univ : Set ℂ) l).1 → ∀ e : Side, ∀ h', fieldCongr (sd (dual K)).r h h' →
      (N43_1Fin.codeO (sd (dual K)) (z m) (N36_2Fin.ang e * (sd (dual K)).σ) (ratW (univ : Set ℂ) l).1 (ratW (univ : Set ℂ) l).2 (restrictField (ratW (univ : Set ℂ) l).2 h')).Prefix
        (planeBranch (z m) (e.select (L m h) (R m h))) := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun l => ?_
    by_cases hm : z m ∈ points (ratW (univ : Set ℂ) l).1
    · refine (N36_2Fin.code_branch hk (A := fun e h => e.select (L m h) (R m h)) (fun e => ?_) (hw.pair l) hm).mono fun h hh _ => hh
      cases e with
      | left => exact (hR.two m).1
      | right => exact (hR.two m).2
    · exact ae_of_all _ fun h h1 => absurd h1 hm
  have hlen : ∀ᵐ h ∂plaw (sd (dual K)), ∀ j s (y : ℚ × ℚ), (⟨y.1, y.2⟩ : ℂ) ∈ H → ∀ l, Fit (dual K) (L j h) (R j h) l →
      Cvd (Gf K ⟨y.1, y.2⟩ s (l.unsigned (dual K) (z j) (wallSection (dual K) (L j) id h)))
        (l.chartAt (z j) ∘ Gp K ⟨y.1, y.2⟩ (l.unsigned (dual K) (z j) (wallSection (dual K) (L j) id h)))
        (cds (dual K) s.θ z (ratW (univ : Set ℂ)) (wallSection (dual K) (L j) id h)) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun s => ae_all_iff.2 fun y => ?_
    by_cases hy : (⟨y.1, y.2⟩ : ℂ) ∈ H
    · exact (lens_cvd I.h343 I.h344 hK hy s hq hw (hR.two j)).mono fun h hh _ => hh
    · exact ae_of_all _ fun h h1 => absurd h1 hy
  have hcode' := hcode.and hlen
  rw [← N36_2Fin.law_swp hk] at hcode'
  have hcl := ae_of_ae_map (N36_2Fin.measurable_swp hk).aemeasurable hcode'
  filter_upwards [N50_2Fin.mk_ae I K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR, N50_2Fin.blo_ae I K z L R hK hR, N50_2Fin.resStep I K z L R hK hR,
    arcsStep I K z L R hK hR,
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (N50_2Fin.rv_ae I hK),
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (N50_2Fin.stg_ae hK.1),
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) hv,
    ae_all_iff.2 fun j => N48_1Fin.past_ae I.h344 hK (N48_3Fin.fill_dev hK.1 I.h362).cont (hR.two j), hcl] with h hM hS hB hr hA hV hG hf hP hl i j hc s
  obtain ⟨hcd, hln⟩ := hl
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q, θ, B⟩ := hB i j hc
  have G := hG j _ S.walls S.scaled
  obtain ⟨hqV, T₀, e1, e2, e3, e4⟩ := cut_sw M hc S B G (hV j _ S.walls S.scaled) (hf j _ S.walls S.scaled).2.2.2 (N48_1Fin.dual_wide hK)
  obtain ⟨T₁, hT, e1', hch⟩ := cut_ch M hc S B G (hV j _ S.walls S.scaled) (hf j _ S.walls S.scaled).2.2.2
  obtain rfl : T₁ = T₀ := by have := e1'.symm.trans e1; exact_mod_cast this
  have hd := hr i j hc
  have he := depths hd
  -- a rational point which is swallowed at the same time
  obtain ⟨ε, hε, hnear⟩ := N50_2Fin.near_label G.good hqV e1 e2
  obtain ⟨y, hy⟩ : ∃ y : ℚ × ℚ, (⟨y.1, y.2⟩ : ℂ) ∈ ball (hst K z L R h i j).qV ε := by
    have h1 : DenseRange fun x : ℚ × ℚ => (⟨(x.1 : ℝ), (x.2 : ℝ)⟩ : ℂ) :=
      (Complex.equivRealProdCLM.symm.toHomeomorph.surjective.denseRange).comp
        ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))) Complex.equivRealProdCLM.symm.continuous
    exact h1.exists_mem_open isOpen_ball ⟨_, mem_ball_self hε⟩
  obtain ⟨hyH, ey⟩ := hnear _ hy
  obtain ⟨N, -, -, w1, -, HN⟩ := (hP j).lens hK
  obtain ⟨hF, hfld, -⟩ := HN _ S.walls S.scaled
  have h1 := hln j s y hyH _ hF
  have hv' : signedIn (dual K) ((N36_2Fin.dl (hst K z L R h i j).V (-N - 1)).unsigned (dual K) (z j) (wallSection (dual K) (L j) id (N36_2Fin.swp (dual K) h))) = (hst K z L R h i j).v :=
    hfld.symm
  have ts : tsw ⟨y.1, y.2⟩ (criticalStage K (hst K z L R h i j).v) = T₁ := by
    unfold tsw
    exact (congrArg ENNReal.toNNReal ey).trans (ENNReal.toNNReal_coe _)
  have e5 : N50_2Fin.word (hst K z L R h i j) = wd K (depth (hst K z L R h i j)) := rfl
  have ed : dps (wd K (depth (hst K z L R h i j))) = depth (hst K z L R h i j) := funext fun s => by cases s <;> rfl
  have ew : wsw K ⟨y.1, y.2⟩ (criticalStage K (hst K z L R h i j).v) = wd K (depth (hst K z L R h i j)) := by
    unfold wsw; rw [ts, ← e5, e3]
  have h0 : Xs0 K ⟨y.1, y.2⟩ s (criticalStage K (hst K z L R h i j).v, (hst K z L R h i j).v) = finalArc (hst K z L R h i j) s := by
    unfold Xs0
    rw [finalArc_eq]
    show arc K (dps (wsw _ _ (criticalStage K _))) _ s = _
    rw [ew, ed, ts, e4]
  have htr : (finalArc (hst K z L R h i j) s).trace ⊆ closure half := by
    by_cases hs : ft (depth (hst K z L R h i j)) s = pole
    · rw [finalArc_eq]; unfold arc
      rw [ite_eq_right (not_not.2 hs), N40_4Fin.const_trace]
      exact singleton_subset_iff.2 N1_1.pole_mem_closure_half
    · rw [finalArc_eq]; exact (hA i j hc).sub s hs
  have hcnd : Cnd K ⟨y.1, y.2⟩ (criticalStage K (hst K z L R h i j).v) := by
    refine ⟨fun e => ENNReal.coe_ne_top (ey.symm.trans e), ?_⟩
    rw [ew]
    exact ⟨rfl, rfl, by show Dep (dps _); rw [ed]; exact he⟩
  have hX : Gf K ⟨y.1, y.2⟩ s ((N36_2Fin.dl (hst K z L R h i j).V (-N - 1)).unsigned (dual K) (z j) (wallSection (dual K) (L j) id (N36_2Fin.swp (dual K) h))) = finalArc (hst K z L R h i j) s := by
    unfold Gf
    rw [hv']
    unfold Xsw
    rw [h0]
    exact ite_eq_left ⟨hcnd, htr⟩
  have hY : Gp K ⟨y.1, y.2⟩ ((N36_2Fin.dl (hst K z L R h i j).V (-N - 1)).unsigned (dual K) (z j) (wallSection (dual K) (L j) id (N36_2Fin.swp (dual K) h))) =
      exchange ∘ (criticalStage K (hst K z L R h i j).v).zipChart T₁ ∘ exchange := by
    unfold Gp Psw
    rw [hv', ts]
    exact ite_eq_right hT.ne'
  rw [hX, hY, N36_2Fin.chartAt_dl] at h1
  refine (h1.congr htr fun x hx => ?_).pre fun p => ⟨p.1.1, ?_⟩
  · show (hst K z L R h i j).V.chartAt _ (exchange _) = (hst K z L R h i j).V.chartAt _ (exchange (toV _ (exchange x)))
    rw [hch (exch_cl hx)]
    rfl
  · have h2 := hcd p.1.1 p.1.2 p.2 s _ (N36_2Fin.field_congr (dual K) (L j) (N36_2Fin.swp (dual K) h))
    obtain ⟨N', -, -, w1', -⟩ := (hP p.1.1).lens hK
    rw [flp_branch _ _ _ _ _ _ w1'] at h2
    refine subarc_of_prefix ?_
    show Curve.Prefix (N43_1Fin.codeO (sd (dual K)) _ (s.θ * _) _ _ _) _
    have : s.θ = N36_2Fin.ang s := by cases s <;> simp [Side.θ, N36_2Fin.ang, Side.select, Side.sign]
    rw [this]
    exact h2

end IGBlueprint.Lib.N63_1Fin
