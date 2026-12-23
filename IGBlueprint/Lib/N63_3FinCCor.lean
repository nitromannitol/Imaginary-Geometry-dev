import IGBlueprint.Lib.N63_3FinCAgn
import IGBlueprint.Lib.N63_3FinCGap
import IGBlueprint.Lib.N65_3FinMee

/-!
# Node 63.3: a landing against the wall

`cor_gap`: a stem comes to a corner of its slit, along the ray `Q`, and the line is the ray `P` on the other side of this corner. If the field in the opened slit has one
boundary value on the two sides of the corner, then `P` and `Q` meet with the height gap zero. **`Hos.land_con`**: the contact at a landing, with its height gap. **`Hos.agn_land`**: a landing against the wall goes on
along the line. **`againstStep`**: the step.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit LogLift width_pos)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_8Fin (Sample Banked bv_mono bv_shift LandBankE testOf)
open IGBlueprint.Lib.N63_1Fin (Pw Pw_facts PairOk Ji)
open IGBlueprint.Lib.N28_2Fin (Co IsPath Twin sameOut_iff signed_tr)
open IGBlueprint.Lib.N65_3Fin (Land Corner corner_cht bank_clock corner_gap opened seg stem_nc)

variable {k δ x η v : ℝ} {f : ℂ → ℂ} {β : ℂ → ℝ} {ψ : PlaneField} {St : Curve} {z : ℂ} {e : Side → ℝ} {p : ℝ} {P Q A B : Passage} {σ : Side} {b ω : ℝ → ℝ}

/-- **The height gap at the landing of a stem is zero**, if the field has one boundary value on the two sides of the corner. -/
theorem cor_gap (hk : flowing k) (S : Slit St z x e p) {T : ℝ → ℂ} (hT : LogLift z St T) (hL : Land ⊤ f β x δ) (hW : N65_3Fin.Wall f P σ x δ b)
    (hη : η ∈ Ioo (0 : ℝ) 1) (o1 : ContinuousOn ω (Icc (1 - η) 1)) (o2 : StrictMonoOn ω (Icc (1 - η) 1))
    (o4 : ∀ t ∈ Icc (1 - η) 1, ω t ∈ Q.I ∧ f (value (St.run t)) = Q.pos (ω t)) {s' t' : ℝ} (tA : Twin P A (b x) s') (tB : Twin Q B (ω 1) t')
    (hA : ∀ᶠ t in 𝓝 s', Banked k ψ A t) (hB : ∀ᶠ t in 𝓝 t', Banked k ψ B t) {ε : ℝ} (hε : 0 < ε)
    (v1 : boundaryValue (coordField hWin (fun z => f (hf St z)) (fun z => β (hf St z) + St.hydroArg z) (chi k) ψ)
      {y | σ.sign * (y - e σ.opp) ∈ Ioo 0 ε} v)
    (v2 : boundaryValue (coordField hWin (fun z => f (hf St z)) (fun z => β (hf St z) + St.hydroArg z) (chi k) ψ)
      {y | σ.opp.sign * (y - e σ.opp) ∈ Ioo 0 ε} v) : P.signed Q k (b x) (ω 1) σ 0 := by
  simpa using cor_two hk S hT hL hW hη o1 o2 o4 tA tB hA hB hε v1 v2

/-- The finite value of a continuous map. -/
theorem vl_cont {Y : Type} [TopologicalSpace Y] {F : Y → Sph} {R : Set Y} (hc : ContinuousOn F R) (hF : ∀ y ∈ R, F y = pt (value (F y))) :
    ContinuousOn (fun y => value (F y)) R := by
  refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff.2 (hc.congr fun y hy => (hF y hy).symm)

/-- Two readings in succession. -/
theorem coord_two {χ c c' : ℝ} {F G : ℂ → ℂ} {A B : ℂ → ℝ} (g1 : DifferentiableOn ℂ F H) (g2 : InjOn F H) (g3 : MapsTo F H H) (hA : ContinuousOn A H)
    (f1 : DifferentiableOn ℂ G H) (f2 : InjOn G H) (hB : ContinuousOn B H) (h : PlaneField) :
    coordField hWin F A χ (shift (coordField hWin G B χ (shift h c')) c) = shift (coordField hWin (fun z => G (F z)) (fun z => B (F z) + A z) χ h) (c' + c) := by
  have f3 : MapsTo G (points hWin) (points (⊤ : Window)) := fun _ _ => mem_univ _
  have hBA : ContinuousOn (fun z => B (F z) + A z) H := (hB.comp g1.continuousOn g3).add hA
  unfold coordField
  rw [← N21_2.pullAdd_shift_window (U := ⊤) (V := hWin) f1 f2 f3 (c_mul hB χ), N63_1Fin.sh_sh,
    N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) f1 f2 f3 (c_mul hB χ) g1 g2 g3 (c_mul hA χ),
    ← N21_2.pullAdd_shift_window (U := ⊤) (V := hWin) (f := fun z => G (F z)) (b := fun z => -χ * (B (F z) + A z)) (f1.comp g1 g3)
      (fun z hz w hw e => g2 hz hw (f2 (g3 hz) (g3 hw) e)) (fun _ _ => mem_univ _) (c_mul hBA χ)]
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => by ring) _

namespace Hos

variable {S : Set Sample} {d : Host} {u : ℂ} {s : Side} (h : Hos S d u s)
include h

/-- The outward chart reads the field of the arrival. -/
theorem out_fld : ∃ B, Lift H (localCoord d.outC) B ∧ DifferentiableOn ℂ (localCoord d.outC) H ∧ InjOn (localCoord d.outC) H ∧
    centeredOut (dual d.K) d.g = coordField hWin (localCoord d.outC) B (chi (dual d.K)) (shift d.b.h (-π * chi (dual d.K))) := by
  have r := host_rdg (M := id) h.flow.1 h.ctx.hc ((out_rdg (dual d.K) d.g).congr fun z _ => rfl) fun z hz => ⟨rfl, hz⟩
  obtain ⟨B, hB, e⟩ := r.ex
  exact ⟨B, hB, r.hol, r.inj, e⟩

/-- The heights on the two sides of the corner agree. -/
theorem land_val (hx : 0 < (arr d u s).chosen.sign * (arr d u s).x) : (arr d u s).c = arriveHeight (dual d.K) (arr d u s).index s.opp := by
  obtain ⟨hc, h0⟩ := h.lan.idx hx
  rw [hc] at hx
  have h1 : (arr d u s).c = _ := arr_c h.ctx.hK s s d.g hx
  rw [h1]
  have h2 : (arr d u s).index = s.select 1 0 := by
    unfold Arrival.chosen at hc
    unfold Arrival.turns at h0
    generalize (arr d u s).index = n at hc h0
    split_ifs at hc h0 with h
    · subst hc; show n = 0; omega
    · subst hc; show n = 1; omega
  rw [h2]
  unfold arriveHeight
  cases s <;> simp [Side.opp, Side.select, Side.sign] <;> ring

/-- **The contact at the landing.** The ray `l` comes with the stem to the point `x` of the side `σ`, where the line is the arm of the side `σ`, which runs towards the
origin. The height gap is the difference of the heights on the two sides of the corner `σ.opp`. -/
theorem land_con {σ : Side} (hx : 0 < σ.sign * (arr d u s).x) {l : ℕ} {v : ℝ} (hA : Inc (d.outC ∘ zr (arr d u s)) (Ps (Pw d l s)) 1 v) :
    ∃ T : ℝ → ℝ, Nwl d.outC (arr d u s).x σ.opp (Pw d d.i σ) T |(arr d u s).x| ∧ ∃ A C s' t' O,
      (Pw d d.i σ).pos (T (arr d u s).x) ∈ points O ∧ Twin (Pw d d.i σ) A (T (arr d u s).x) s' ∧ Twin (Pw d l s) C v t' ∧ A.freshAt C s' t' ∧
      A.rule C (dual d.K) s' t' ∧ LandBankE (dual d.K) (testOf S) (restrictField O d.b.h) A C s' t' ∧
      A.signed C (dual d.K) s' t' σ (arriveHeight (dual d.K) (arr d u s).index σ.opp - (arr d u s).c) := by
  have S0 := h.slit
  obtain ⟨E, hE, -⟩ := h.rys
  obtain ⟨T, t1, t2, t3⟩ := c_wall h.ctx (E := E d.i) (fun s => hE d.i s) σ
  obtain ⟨nE, n, hn⟩ := hE d.i σ
  obtain ⟨p1, p2, -⟩ := Pw_facts nE hn
  obtain ⟨nE', n', hn'⟩ := hE l s
  obtain ⟨p1', p2', -⟩ := Pw_facts nE' hn'
  obtain ⟨B, hB, f1, f2, hfld⟩ := h.out_fld
  obtain ⟨T₀, hT₀⟩ := h.logl
  have hcont := N63_1Fin.outC_cont h.ctx.X
  -- the chart near the landing
  set x := (arr d u s).x with hxd
  set δ := |x| with hδ
  have hδ0 : 0 < δ := abs_pos.2 h.skp.xz
  have hray : ∀ y ∈ Ioo (x - δ) (x + δ), y ∈ σ.ray := fun y hy => by
    show 0 < σ.sign * y
    cases hs : σ <;> rw [hs] at hx <;> simp only [Side.sign] at hx ⊢
    · rw [hδ, abs_of_neg (by linarith)] at hy; linarith [hy.2]
    · rw [hδ, abs_of_pos (by linarith)] at hy; linarith [hy.1]
  have hval : ∀ w ∈ N65_3Fin.near x δ, pt w ∈ closure half ∧ d.outC (pt w) = pt (localCoord d.outC w) := by
    rintro w (hw | ⟨y, hy, rfl⟩)
    · refine ⟨subset_closure ⟨w, hw, rfl⟩, ?_⟩
      obtain ⟨z, -, e⟩ := N63_1Fin.outC_mem h.ctx.X (⟨w, hw, rfl⟩ : pt w ∈ half)
      show _ = pt (value (d.outC (pt w))); rw [← e]; rfl
    · refine ⟨N7_3Fin.realPt_mem y, ?_⟩
      show d.outC (realPt y) = pt (value (d.outC (realPt y)))
      rw [t3 y (hray y hy)]; rfl
  have hL : Land ⊤ (localCoord d.outC) B x δ := by
    refine ⟨hδ0, ?_, fun w hw w' hw' e => ?_, f1, fun _ _ => mem_univ _, hB⟩
    · exact vl_cont (F := fun w : ℂ => d.outC (pt w)) (hcont.comp OnePoint.continuous_coe.continuousOn fun w hw => (hval w hw).1) fun w hw => (hval w hw).2
    · have h1 := outC_inj h.ctx.hc (hval w hw).1 (hval w' hw').1 (by rw [(hval w hw).2, (hval w' hw').2, e])
      exact OnePoint.coe_injective h1
  have hW : N65_3Fin.Wall (localCoord d.outC) (Pw d d.i σ) σ x δ T := by
    refine ⟨t1.mono hray, fun y hy y' hy' hyy => ?_, fun y hy => ⟨p2 ▸ mem_univ _, ?_⟩⟩
    · have h1 := t2 (hray y hy) (hray y' hy') hyy
      have h2 : σ.sign * T y' < σ.sign * T y := h1
      show σ.opp.sign * T y < σ.opp.sign * T y'
      rw [N63_1Fin.sign_opp]; linarith
    · show value (d.outC (realPt y)) = _
      rw [t3 y (hray y hy), p1]; rfl
  -- the ray along the stem
  obtain ⟨T₁, hT₁, v₀, ω, hω⟩ := hA
  set η := min (1 - T₁) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hs : Icc (1 - η) 1 ⊆ Icc T₁ 1 := Icc_subset_Icc_left (by linarith [min_le_left (1 - T₁) (1 / 2)])
  have h11 : (1:ℝ) ∈ Icc (1 - η) 1 := ⟨by linarith, le_rfl⟩
  have hrun : ∀ t ∈ Icc (1 - η) 1, (arr d u s).stem.run t = pt (value ((arr d u s).stem.run t)) := fun t ht => by
    rcases ht.2.lt_or_eq with h1 | h1
    · obtain ⟨w, -, e⟩ := S0.run_half ⟨(show 0 ≤ t by linarith [ht.1]), h1⟩
      rw [← e]; rfl
    · rw [h1, show (arr d u s).stem.run 1 = realPt x from S0.finish]; rfl
  have o4 : ∀ t ∈ Icc (1 - η) 1, ω t ∈ (Pw d l s).I ∧ localCoord d.outC (value ((arr d u s).stem.run t)) = (Pw d l s).pos (ω t) := fun t ht => by
    refine ⟨p2' ▸ mem_univ _, ?_⟩
    have h1 := hω.eq t (hs ht)
    have h2 : zr (arr d u s) t = (arr d u s).stem.run t := ite_eq_left ht.2
    simp only [Function.comp_apply, h2] at h1
    show value (d.outC (pt _)) = _
    rw [← hrun t ht, h1]; rfl
  have hω1 : ω 1 = v := hω.hi
  have o1 := hω.cont.mono hs
  have o2 := hω.mono.mono hs
  -- the common point
  have hx0 : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  have hPQ : (Pw d d.i σ).pos (T x) = (Pw d l s).pos v := by
    rw [← hω1, ← (o4 1 h11).2, ← (hW.mem x hx0).2, show (arr d u s).stem.run 1 = realPt x from S0.finish]; rfl
  obtain ⟨pP, pQ, hPQ1⟩ := h.pair d.i l σ s
  obtain ⟨-, -, hPQ2⟩ := h.pair l d.i s σ
  have hτI : T x ∈ (Pw d d.i σ).I := p2 ▸ mem_univ _
  have hβI : v ∈ (Pw d l s).I := p2' ▸ mem_univ _
  have hns : ¬ (Pw d d.i σ).sameIn (Pw d l s) (T x) v := by
    refine N65_3Fin.apart pP pQ hτI hβI (N65_3Fin.wall_nhds hδ0 hW) (Eventually.frequently ?_)
    have h6 : 1 - η < 1 := by linarith
    have h7 : ω (1 - η) < v := hω1 ▸ o2 ⟨le_rfl, h6.le⟩ h11 h6
    filter_upwards [Ioo_mem_nhdsLT h7] with q hq
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc h6.le o1 (hω1.symm ▸ Ioo_subset_Icc_self hq)
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e => by rw [e, hω1] at hq; exact lt_irrefl _ hq.2
    rintro ⟨y, hy, e⟩
    obtain ⟨z, hz, ez'⟩ := S0.run_half ⟨(show 0 ≤ t by linarith [ht.1]), ht1⟩
    have h8 : localCoord d.outC z = (Pw d l s).pos (ω t) := by
      rw [← (o4 t ht).2, ← ez']; rfl
    have h9 := hL.inj (Or.inr ⟨y, hy, rfl⟩) (Or.inl hz) (e.trans h8.symm)
    have : 0 < z.im := hz
    rw [← h9] at this; simp at this
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, -, bC, hlb⟩ := hPQ1 (T x) hτI v hβI hPQ hns
  obtain ⟨-, A', -, s'', -, -, -, -, tA', -, -, -, bA', -⟩ := hPQ2 v hβI (T x) hτI hPQ.symm fun h => hns (N65_3Fin.sameIn_symm h)
  -- the boundary values
  obtain ⟨-, -, ε, hε, -, hbv⟩ := h.lan.facts.law.1
  have hfd : coordField hWin (fun z => localCoord d.outC (hf (arr d u s).stem z)) (fun z => B (hf (arr d u s).stem z) + (arr d u s).stem.hydroArg z) (chi (dual d.K)) d.b.h =
      shift (arr d u s).unzipped (-(-π * chi (dual d.K) + (arr d u s).θ * chi (dual d.K))) := by
    have h1 := coord_two (χ := chi (dual d.K)) (c := (arr d u s).θ * chi (dual d.K)) (c' := -π * chi (dual d.K)) (N63_6Fin.slit_near S0).diff (N63_6Fin.slit_near S0).inj
      (fun w hw => (S0.ext_sub_H (S0.bij.mapsTo hw)).1) (N63_6Fin.slit_lift S0).1.1 f1 f2 hB.1 d.b.h
    rw [← hfld] at h1
    have h2 : (arr d u s).unzipped = _ := h1
    rw [h2, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  have w1 := (hbv σ.opp).2
  have w2 := (hbv σ.opp).1
  rw [show (arr d u s).k = dual d.K from rfl] at w1
  have hS := cor_two (P := Pw d d.i σ) (Q := Pw d l s) (b := T) (ω := ω) h.flow S0 hT₀ hL hW ⟨hη0, by linarith⟩ o1 o2 o4 tA' (hω1.symm ▸ tC) bA' bC
    hε (by
      rw [hfd]
      refine bv_mono (bv_shift w1) fun y hy => ?_
      have hy : σ.sign * (y - (arr d u s).port σ.opp) ∈ Ioo 0 ε := hy
      show σ.opp.sign * ((arr d u s).port σ.opp - y) ∈ Ioo 0 ε
      rw [N63_1Fin.sign_opp]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (by rw [hfd]; exact bv_shift w2)
  rw [hω1, add_sub_add_right_eq_sub] at hS
  exact ⟨T, nwl_of (M := id) (y₀ := x) (p := id) h.ctx.hc t1 t2 p1 t3 (mapsTo_id _) hδ0 continuousOn_id strictMonoOn_id (fun y hy => hray y hy) fun _ _ => rfl,
    A, C, s', t', O, haO, tA, tC, hfr, hrl, hlb, signed_tr tA tC hS⟩

/-- **A landing against the wall.** -/
theorem agn_land (hx : 0 < (arr d u s).chosen.sign * (arr d u s).x) {l : ℕ} {v : ℝ}
    (hA : Inc (d.outC ∘ zr (arr d u s)) (Ps (Pw d l s)) 1 v) : Onw d (Pw d l s) v := by
  have hcs := (h.lan.idx hx).1
  have h0 := h.land_val hx
  rw [hcs] at hx
  obtain ⟨T, hN, A, C, s', t', O, -, tA, tC, -, hrl, -, h1⟩ := h.land_con hx hA
  rw [← h0, sub_self] at h1
  obtain ⟨a₁, ha, b₁, hb, h2, h3, h4⟩ := ((hrl.2.1 _ _ h1).2.2.2.1).1 (mul_zero _)
  have h5 := (sameOut_iff tA.pb tC.pb tA.hb tC.hb).1 ⟨a₁, ha, b₁, hb, h2, h3, h4.1⟩
  exact onw_of (F := d.outC) hN (Eventually.of_forall fun y => ⟨y, rfl⟩) ((tC.co.trans h5.symm).trans tA.symm.co)

end Hos

/-- **The step `AgainstStep`.** -/
theorem againstStep (R25 : N43_2Fin.R25.Repaired25_6) : AgainstStep := by
  intro I u hu
  obtain ⟨S, hS⟩ := hos_host R25 I hu
  refine every_mono hS fun d hK h s => ?_
  intro a t ht hA l v hv
  rcases hA with ⟨rfl, h1⟩ | ⟨r, hr, rfl, x, p, h1, h2, h3⟩
  · exact (h s).agn_land h1 hv.2
  · exact (h s).agn_last hr h1 h2 h3 hv.2

end IGBlueprint.Lib.N63_3Fin
