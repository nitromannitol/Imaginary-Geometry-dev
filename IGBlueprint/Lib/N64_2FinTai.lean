import IGBlueprint.Lib.N64_2FinSid
import IGBlueprint.Lib.N64_2FinCoo
import IGBlueprint.Lib.N60_3FinJoi
import IGBlueprint.Lib.N8_2FinJn
import IGBlueprint.Lib.N31_5FinDefs

/-!
# Node 64.2: the branch after the fusion

`chart_eq`: the chart of the cell of the target is the chart of the inner cell followed by the chart of the frame, and the two unsigned fields
are equal: both charts have the target at `i`, and both fields have the constant boundary value of the same side (`rigid`). `tailStep`: the step
`TailStep`; after the fusion both branches are the rooted branch of this field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clk Clocked)
open IGBlueprint.Lib.N51_1Fin.Tre (Ck kk KK fused_ck)

local notation "I" => unitInterval

variable {d : TargetFrame} {C : Chamber} {D₀ : RoundCell} {u : ℂ}

/-- A curve is its first part followed by its last part. -/
theorem join_cut (c : Curve) {t : ℝ} (ht : t ∈ I) : (c.part 0 t).join (c.part t 1) = c := by
  have h1 : (c.part 0 t).join (c.part t 1) =
      Curve.ofFun (N60_3Fin.cat (fun s => c.run (0 + (t - 0) * s)) fun s => c.run (t + (1 - t) * s)) :=
    N60_3Fin.join_fun ((N59_2Fin.continuous_run c).comp (by fun_prop)).continuousOn ((N59_2Fin.continuous_run c).comp (by fun_prop)).continuousOn
      (by simp)
  rw [h1]
  refine (N62_7Fin.ofFun_reparam (g := c.run) (φ := fun v => if v ≤ 1/2 then t * (2 * v) else t + (1 - t) * (2 * v - 1))
    (N59_2Fin.continuous_run c).continuousOn ⟨?_, ?_, ?_⟩ fun v hv => ?_).trans (N62_7Fin.ofFun_run c)
  · intro v hv w hw hvw
    show (if v ≤ 1/2 then _ else _) ≤ (if w ≤ 1/2 then _ else _)
    split_ifs with h1 h2 h2
    · exact mul_le_mul_of_nonneg_left (by linarith) ht.1
    · nlinarith [ht.1, ht.2]
    · linarith
    · nlinarith [ht.2]
  · intro v hv
    show (if v ≤ 1/2 then _ else _) ∈ Icc (0:ℝ) 1
    split_ifs with h1
    · exact ⟨mul_nonneg ht.1 (by linarith [hv.1]), by nlinarith [ht.1, ht.2]⟩
    · push Not at h1
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.2, hv.2]⟩
  · intro y hy
    by_cases h : y ≤ t
    · rcases ht.1.eq_or_lt with h0 | h0
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp; linarith [hy.1]⟩
      · refine ⟨y / t / 2, ⟨by have := hy.1; positivity, ?_⟩, ?_⟩
        · have := (div_le_one h0).2 h; linarith
        · have := (div_le_one h0).2 h
          simp only; rw [ite_eq_left (by linarith)]; field_simp
    · push Not at h
      have h0 : 0 < 1 - t := by linarith [hy.2]
      have h2 : 0 < (y - t) / (1 - t) := div_pos (by linarith) h0
      have h3 : (y - t) / (1 - t) ≤ 1 := (div_le_one h0).2 (by linarith [hy.2])
      refine ⟨((y - t) / (1 - t) + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simp only; rw [ite_eq_right (by linarith)]; field_simp; ring
  · show c.run (if v ≤ 1/2 then _ else _) = N60_3Fin.cat _ _ v
    unfold N60_3Fin.cat
    split_ifs
    · simp
    · rfl

/-- A curve is a beginning followed by the rest. -/
theorem join_after {a b : Curve} (h : a.Prefix b) : a.join (b.after a) = b ∧ a.finish = (b.after a).start := by
  obtain ⟨t, ht, h1⟩ := h
  have h2 : ∃ c, ∃ t ∈ I, b.part 0 t = a ∧ b.part t 1 = c := ⟨_, t, ht, h1, rfl⟩
  obtain ⟨s, hs, h3, h4⟩ := Classical.epsilon_spec h2
  change b.part s 1 = b.after a at h4
  rw [← h4, ← h3]
  exact ⟨join_cut b hs, (N31_6.finish_part _ _ _).trans (N31_6.start_part _ _ _).symm⟩

theorem ends_map {c : Curve} {F : SphereMap} (hc : c.trace ⊆ closure half) (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) :
    (c.map F).start = F c.start ∧ (c.map F).finish = F c.finish := by
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen (hF.mono hc) (hi.mono hc)
  have h0 := hσ.run 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hσ.run 1 ⟨zero_le_one, le_rfl⟩
  rw [hσ.zero] at h0; rw [hσ.one] at h1
  exact ⟨h0, h1⟩

/-- What is used of the chart of the cell of a target. -/
theorem Amb.ck {K : ℝ} {w : Word} {e : Sph} {g : HField} {T : Curve} (h : Amb K w e u g T) :
    Ck u (radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) := fused_ck (d := fusedAt K w g u) h.hu h.run _

theorem Amb.cell_kk {K : ℝ} {w : Word} {e : Sph} {g : HField} {T : Curve} (h : Amb K w e u g T) :
    Fusion.cell (fusedAt K w g u) = pt '' (kk u (radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) '' H) := by
  have h1 : Extended (Fusion.chart (fusedAt K w g u)) half (Fusion.cell (fusedAt K w g u)) := h.root.1.2.1
  rw [← h1.1.2.2.1.image_eq, image_image]
  show _ '' (pt '' H) = _
  rw [image_image]
  exact image_congr fun z hz => h.ck.K_pt hz

/-- **The charts and the unsigned fields agree.** -/
theorem chart_eq (h : Setup d C D₀ u)
    (hp : Fusion.past (fusedAt d.K d.w d.g u) = (lead d D₀).join ((Fusion.past (inner d D₀ u)).map (d.toCell D₀)))
    (hs : Fusion.side (fusedAt d.K d.w d.g u) = Fusion.side (inner d D₀ u)) :
    EqOn (Fusion.chart (fusedAt d.K d.w d.g u)) (d.toCell D₀ ∘ Fusion.chart (inner d D₀ u)) (closure half) ∧
      Fusion.unsigned (fusedAt d.K d.w d.g u) = Fusion.unsigned (inner d D₀ u) ∧
      MapsTo (Fusion.chart (inner d D₀ u)) (closure half) (closure half) ∧ ContinuousOn (Fusion.chart (inner d D₀ u)) (closure half) := by
  obtain ⟨a, b, θ, L, -⟩ := h.lay
  have hK0 : 0 < d.K := by linarith [h.hK.1]
  have hq := h.frm.target (target_pt h.frm h.sur)
  have hE := h.inn.1
  have hD := h.out
  obtain ⟨e1, -, -, -, e4, -⟩ := hE.past_fun
  obtain ⟨t, ht, h2⟩ := h.inn.2.2
  have hst : (Fusion.past (inner d D₀ u)).start = pt 0 := by
    show (Fusion.past (fusedAt d.K _ _ _)).start = _
    rw [← h2, N31_6.start_part]; exact hE.start
  have hcell := (cellEqStep d C D₀ u h.hK h.he h.he0 h.band h.sur h.cell h.out ⟨e4, hst⟩ hp (cutStep d C D₀ u h).2).1
  have cE := hE.ck
  have cD := hD.ck
  have kE : Fusion.cell (inner d D₀ u) = _ := hE.cell_kk
  rw [hD.cell_kk, kE] at hcell
  set q := d.relative D₀ u
  set F := d.toCell D₀ with hF
  set kD := kk u (radialTarget d.K d.w u d.g).W (Fusion.time (fusedAt d.K d.w d.g u)) with hkD
  set kI := kk q (radialTarget d.K (D₀.b.innerWord d.K) q (d.gapField D₀)).W (Fusion.time (fusedAt d.K (D₀.b.innerWord d.K) (d.gapField D₀) q)) with hkI
  have gc := gap_crd hK0 h.frm h.cell
  have uE : Crd (-chi d.K) kI (-Fusion.unsigned (inner d D₀ u)) (d.gapField D₀) := uns_crd (d := inner d D₀ u) cE
  have uD : Crd (-chi d.K) kD (-Fusion.unsigned (fusedAt d.K d.w d.g u)) d.g := uns_crd (d := fusedAt d.K d.w d.g u) cD
  have cc := gc.comp uE
  have Fpt : ∀ z ∈ H, F (pt z) = pt (localCoord F z) := fun z hz => by
    obtain ⟨y, hy, e⟩ := L.hf (⟨z, hz, rfl⟩ : pt z ∈ half)
    show F (pt z) = pt (value (F (pt z)))
    rw [← e]; rfl
  -- the change between the two charts
  have hbD : BijOn kD H (kD '' H) := uD.inj.bijOn_image
  have hr : (localCoord F ∘ kI) '' H = kD '' H := by
    have h3 : pt '' (kD '' H) = pt '' ((localCoord F ∘ kI) '' H) := by
      rw [hcell]; simp only [image_image]
      exact image_congr fun z hz => Fpt _ (uE.maps hz)
    exact (OnePoint.coe_injective.image_injective h3).symm
  have hbE : BijOn (localCoord F ∘ kI) H (kD '' H) := hr ▸ cc.inj.bijOn_image
  obtain ⟨i1, i2⟩ := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H ⟨uD.diff, hbD⟩
  set m := Function.invFunOn kD H ∘ (localCoord F ∘ kI) with hm
  have mb : BijOn m H H := i2.comp hbE
  have md : DifferentiableOn ℂ m H := i1.comp cc.diff hbE.mapsTo
  have me : EqOn (localCoord F ∘ kI) (kD ∘ m) H := fun z hz => (Function.invFunOn_eq (hbD.surjOn (hbE.mapsTo hz))).symm
  have hcI : kI Complex.I = q := OnePoint.coe_injective ((cE.K_pt I_mem).symm.trans cE.K_centre)
  have hcD : kD Complex.I = u := OnePoint.coe_injective ((cD.K_pt I_mem).symm.trans cD.K_centre)
  have mI : m Complex.I = Complex.I := by
    refine uD.inj (mb.mapsTo I_mem) I_mem ?_
    rw [← (show (localCoord F ∘ kI) Complex.I = kD (m Complex.I) from me I_mem), hcD]
    show localCoord F (kI Complex.I) = u
    rw [hcI]
    exact OnePoint.coe_injective ((Fpt q hq.1).symm.trans hq.2)
  have key := (uD.cancel cc md mb.injOn mb.mapsTo me).neg
  rw [neg_neg, neg_neg, neg_neg] at key
  obtain ⟨A, k, hA, hke⟩ := key.lift
  have hχ : chi d.K ≠ 0 := fun h0 => by
    have hfl : flowing (dual d.K) := ⟨div_pos (by norm_num) hK0, by rw [dual, div_lt_iff₀ hK0]; linarith [h.hK.1]⟩
    have h1 := N31_5Fin.chi_pos hfl
    rw [N57_2Fin.chi_dual hK0, h0, neg_zero] at h1
    exact lt_irrefl _ h1
  have hv := hE.hgt
  change boundaryValue (Fusion.unsigned (inner d D₀ u)) univ ((Fusion.side (inner d D₀ u)).rootHeight d.K) at hv
  rw [← hs] at hv
  obtain ⟨r1, r2⟩ := rigid md mb mI hA hχ hD.hgt hv hke
  have cEc : ContinuousOn (Fusion.chart (inner d D₀ u)) (closure half) := cE.K_cont
  have hm1 : MapsTo (Fusion.chart (inner d D₀ u)) half half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [show Fusion.chart (inner d D₀ u) (pt z) = pt (kI z) from cE.K_pt hz]
    exact ⟨_, uE.maps hz, rfl⟩
  have hm2 : MapsTo (Fusion.chart (inner d D₀ u)) (closure half) (closure half) := hm1.closure_of_continuousOn cEc
  refine ⟨?_, r2.symm, hm2, cEc⟩
  refine EqOn.of_subset_closure (s := half) ?_ cD.K_cont (L.cont.comp cEc hm2) subset_closure subset_rfl
  rintro _ ⟨z, hz, rfl⟩
  show Fusion.chart (fusedAt d.K d.w d.g u) (pt z) = F (Fusion.chart (inner d D₀ u) (pt z))
  rw [show Fusion.chart (inner d D₀ u) (pt z) = pt (kI z) from cE.K_pt hz, show Fusion.chart (fusedAt d.K d.w d.g u) (pt z) = pt (kD z) from cD.K_pt hz,
    Fpt _ (uE.maps hz)]
  have h5 : localCoord F (kI z) = kD (m z) := me hz
  rw [h5, show m z = z from r1 hz]

/-- **The step `TailStep`.** -/
theorem tailStep : TailStep := fun d C D₀ u h hp hs => by
  obtain ⟨c1, c2, c3, c4⟩ := chart_eq h hp hs
  obtain ⟨a, b, θ, L, -⟩ := h.lay
  obtain ⟨-, -, -, -, e4, -⟩ := h.inn.1.past_fun
  obtain ⟨a', b', -, -, -, l1, l2, -⟩ := h.frm.times
  obtain ⟨t, ht, h2⟩ := h.inn.2.2
  have hst : (Fusion.past (inner d D₀ u)).start = pt 0 := by
    show (Fusion.past (fusedAt d.K _ _ _)).start = _
    rw [← h2, N31_6.start_part]; exact h.inn.1.start
  obtain ⟨j1, j2⟩ := join_after h.out.root.2.1.1
  obtain ⟨k1, k2⟩ := join_after h.inn.1.root.2.1.1
  have rD := h.out.root.2.2
  have rE := h.inn.1.root.2.2
  have hR := h.inn.1.rtr
  set F := d.toCell D₀
  set E := inner d D₀ u with hE
  set D := fusedAt d.K d.w d.g u with hD
  change (Fusion.past E).trace ⊆ closure half at e4
  change (Fusion.past D).join ((interiorTarget d.K d.w u d.g).after (Fusion.past D)) = interiorTarget d.K d.w u d.g at j1
  change (Fusion.past E).join ((interiorTarget d.K E.w E.u E.g).after (Fusion.past E)) = interiorTarget d.K E.w E.u E.g at k1
  change (interiorTarget d.K d.w u d.g).after (Fusion.past D) = (N49_2Fin.rootBranch d.K (Fusion.side D) 0 (pt Complex.I) (Fusion.unsigned D)).map (Fusion.chart D) at rD
  change (interiorTarget d.K E.w E.u E.g).after (Fusion.past E) = (N49_2Fin.rootBranch d.K (Fusion.side E) 0 (pt Complex.I) (Fusion.unsigned E)).map (Fusion.chart E) at rE
  change (Fusion.past E).finish = ((interiorTarget d.K E.w E.u E.g).after (Fusion.past E)).start at k2
  change (N49_2Fin.rootBranch d.K (Fusion.side E) 0 (pt Complex.I) (Fusion.unsigned E)).trace ⊆ closure half at hR
  have hc := isClosed_closure (s := half) |>.isCompact
  have h3 : (interiorTarget d.K d.w u d.g).after (Fusion.past D) = ((interiorTarget d.K E.w E.u E.g).after (Fusion.past E)).map F := by
    rw [rD, rE, hs, c2, N17_2Chart.map_map hc hc hR c4 c3 L.cont]
    exact N17_2Chart.map_congr hR c1
  have h4 : ((interiorTarget d.K E.w E.u E.g).after (Fusion.past E)).trace ⊆ closure half := by
    rw [rE, N19_2.trace_map_eq hR c4]
    rintro _ ⟨x, hx, rfl⟩; exact c3 (hR hx)
  obtain ⟨m1, m2⟩ := ends_map e4 L.cont L.inj
  obtain ⟨n1, -⟩ := ends_map h4 L.cont L.inj
  rw [← j1, h3, hp, N8_2Fin.join_assoc' ?_ ?_, ← N8_2Fin.map_join' k2 e4 h4 L.cont, k1]
  · rw [l1, N31_6.finish_part, l2, m1, hst]
  · rw [m2, n1, k2]

end IGBlueprint.Lib.N64_2Fin
