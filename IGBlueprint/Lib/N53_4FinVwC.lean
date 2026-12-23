import IGBlueprint.Lib.N53_4FinVwB
import IGBlueprint.Lib.N53_2FinCrv

/-!
# Node 53.4: the driver at a visit

`tips`: the later tips which are in the domain have preimages under the chart which tend to the driver of 45.1. `coord_exp`: the coordinate `Φ` of the disk
view is a logarithm of the preimage. `driver_eq`: the driver of the disk view is the driver of 45.1, moved by the sheet of the section.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lg bd time_phys phys_time points_dom chart drives_pre Pre)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.RadSew IGBlueprint.Lib.N23_1

variable {U : Window} {d : InwardLift} {o : OuterView} {t₀ : ℝ} {w : ℝ → ℝ}

/-- **Later tips in the disk.** -/
theorem tips (hw : d.drives w) (hS : Seen d o U t₀) {τ : ℕ → ℝ} (h1 : ∀ n, t₀ < τ n) (h2 : Tendsto τ atTop (𝓝 t₀))
    (h3 : ∀ n, d.X (τ n) ∈ points U) : ∃ y : ℕ → ℂ, (∀ n, y n ∈ D ∧ o.f (pt (y n)) = pt (d.X (τ n))) ∧ Tendsto y atTop (𝓝 (cis (w o.time))) := by
  have hc := hw.1
  have hp := drives_pre hw
  have hA := hp.allGen o.time
  have ht : d.time t₀ = o.time := by rw [← hS.phys, time_phys hc]
  have hle : ∀ n, o.time ≤ d.time (τ n) := fun n => ht ▸ (hc.1 (h1 n)).le
  have e1 : ∀ n, o.time + ((d.time (τ n) - o.time).toNNReal : ℝ) = d.time (τ n) := fun n => by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (hle n))]; ring
  set W := N45_1Fin.drv w o.time with hW
  have e2 : ∀ t : ℝ≥0, radialTip W t ∈ closure D := fun t => radialInv_mem_closure hA.cont (hA.gen0 t).1 (mem_closure_D_cis _)
  refine ⟨fun n => radialTip W (d.time (τ n) - o.time).toNNReal, fun n => ?_, ?_⟩
  · have h4 : o.f (pt (radialTip W (d.time (τ n) - o.time).toNNReal)) = pt (d.X (τ n)) := by
      have h5 := hp.read o.time (d.time (τ n) - o.time).toNNReal _ (mem_closure_D_cis (w (d.time (τ n))))
      rw [e1, show pt (cis (w (d.time (τ n)))) = cpt (w (d.time (τ n))) from rfl, hp.tip, phys_time hc] at h5
      rw [← hS.same _ (e2 _), h5]
      congr 3
      show radialInv W _ (cis (w (o.time + _))) = _
      rw [e1]
    exact ⟨(hS.chart.in_iff (e2 _) h4).1 (h3 n), h4⟩
  · have h4 : Continuous (radialTip W) := by
      have := hA.tip 0
      rwa [show shiftW W 0 = W from funext fun u => by simp [shiftW]] at this
    have h5 : radialTip W 0 = cis (w o.time) := by
      rw [← radialCoverTip_exp hA.cont (hA.gen0 0), radialCoverTip_zero hA.cont (hA.gen0 0), N45_1Fin.cis_eq]
      show cis (w (o.time + ((0 : ℝ≥0) : ℝ))) = _
      rw [NNReal.coe_zero, add_zero]
    rw [← h5]
    refine (h4.tendsto 0).comp ?_
    have h6 : Tendsto (fun n => d.time (τ n) - o.time) atTop (𝓝 0) := by
      have := ((hc.2.1.tendsto t₀).comp h2).sub_const o.time
      rwa [ht, sub_self] at this
    have h7 := (continuous_real_toNNReal.tendsto 0).comp h6
    rwa [Real.toNNReal_zero] at h7

/-- **The coordinate of the disk view is a logarithm of the preimage.** -/
theorem coord_exp (hS : Chart U o.time o.f) {Z y : ℂ} (hy : y ∈ D) (h : o.f (pt y) = pt (Complex.exp Z)) : Complex.exp (o.Φ Z) = y := by
  have h1 : o.g (Complex.exp Z) = y := by
    have h2 := Classical.epsilon_spec (p := fun x => x ∈ disc ∧ o.f x = pt (Complex.exp Z)) ⟨pt y, mem_image_of_mem _ hy, h⟩
    have h3 := hS.norm.1.2.2.1.injOn h2.1 (mem_image_of_mem _ hy) (h2.2.trans h.symm)
    show value (InverseOn o.f disc (pt (Complex.exp Z))) = y
    exact congrArg value h3
  have h0 : localCoord o.f y = Complex.exp Z := congrArg value h
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [hS.at_zero] at h0; exact Complex.exp_ne_zero _ h0.symm
  have h4 := hS.lg_spec.2.2 y hy
  rw [ite_eq_right hy0, h0] at h4
  unfold OuterView.Φ
  rw [h1, Complex.exp_sub, show logRatio D (localCoord o.f) (-o.time) y = lg o.f o.time y from rfl, h4]
  field_simp

theorem pd_packed (j : ℤ) (z : ℂ) : packedDeck j (packed z) = packed (deck j z) := by
  rw [N53_2Fin.pd_dk]
  · exact N36_2Fin.dk_pk j z
  · exact .inr (.inr ⟨z, rfl⟩)

variable {K : ℝ} {p : Seed} {h : WPField p.r} {m : ℤ} {c : ThinCut} {T : Set Lens} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {L : Lens} {G : HGraph}

theorem packed_inj {z z' : ℂ} (h : packed z = packed z') : z = z' := N29_5Fin.pk_injective (OnePoint.coe_injective h)

theorem packed_ne (z : ℂ) : packed z ≠ pt 1 := fun h => N29_5Fin.one_notMem_Diam (OnePoint.coe_injective h ▸ N29_5Fin.pk_mem z)

/-- **The driver of the disk view.** -/
theorem driver_eq (hd : d.valid) (hw : d.drives w) (ψ : ℝ ≃o ℝ) (hψ : ∀ t, d.L (ψ t) = S t) (hC : Cut K p h m c U T φ S L)
    (hS : Seen d o U (ψ (φ L c.stop))) (hT : Tip c.K (c.l.signedGap c.p c.h) c.chord) (hf : N53_3Fin.feet c) (ho : ∀ j, N53_3Fin.circleAt o c j) :
    o.w = w o.time + m * fullTurn := by
  have R := hC.str.run
  have hstop := Ioo_subset_Icc_self hC.stop
  have hX : ∀ t, d.X (ψ t) = Complex.exp (S t) := fun t => by rw [← hψ]; exact (hd.2.2.2.2.1 _).1.symm
  obtain ⟨-, x, -, y, -, ⟨a, -, -, a1, -, a2⟩, -⟩ := ho 0
  obtain ⟨a3, a4⟩ := a2 _ left_mem_uIcc
  rw [a1] at a3 a4
  have e0 : o.starts 0 = o.w := by unfold OuterView.starts; simp
  rw [e0] at a3 a4
  -- the value at the driver
  have b1 : c.cut.finish = c.chord.run c.stop := N1_1J.part_finish _ _ _
  have hrun : ∀ v ∈ Icc (0:ℝ) 1, S (φ L v) = Gl L (c.chord.run v) := fun v hv => by rw [hC.chord]; exact R.path L hC.mem v hv
  have hcl : ∀ v ∈ Icc (0:ℝ) 1, c.chord.run v ∈ closure half := fun v hv => by rw [hC.chord]; exact (R.ch L hC.mem).sub ⟨v, hv, rfl⟩
  have b2 : o.impression o.w = packed (deck m (S (φ L c.stop))) := by
    rw [a3, (hf.2.2 0).1, b1, hC.chart _ (hcl _ hstop), pd_packed, hrun _ hstop]
    simp [deck]
  have b3 : d.impression o.time o.w = deck m (S (φ L c.stop)) := by
    have h1 := hS.imp o.w
    rw [b2] at h1
    split_ifs at h1 with h2
    · exact absurd h1 (packed_ne _)
    · exact (packed_inj h1).symm
  -- the later tips
  obtain ⟨v, ζ, c1, c2, c3, c4, c5⟩ := hT c.stop hC.stop
  have hv1 : ∀ n, v n ∈ Icc (0:ℝ) 1 := fun n => ⟨hC.stop.1.le.trans (c1 n).1.le, (c1 n).2.le⟩
  have hlt : ∀ n, φ L c.stop < φ L (v n) := fun n => R.mono L hC.mem hstop (hv1 n) (c1 n).1
  have hin : ∀ n, Complex.exp (S (φ L (v n))) ∈ points U := fun n => by
    rw [hC.dom]
    have h1 := (c5 n).2
    rw [hC.chord] at h1
    refine Run'.in_domain R hC.str.own hC.mem hC.stop (hlt n) ?_
    have h2 : S (φ L (v n)) = Gl L ((crd K p h.rep L).run (v n)) := R.path L hC.mem _ (hv1 n)
    rw [h2]
    exact Run'.not_ex R hC.mem hstop le_rfl h1.1 h1.2
  obtain ⟨y, d1, d2⟩ := tips hw hS (τ := fun n => ψ (φ L (v n))) (fun n => ψ.strictMono (hlt n)) (by
    refine (ψ.continuous.tendsto _).comp ?_
    exact ((R.cont L hC.mem).continuousAt (Icc_mem_nhds hC.stop.1 hC.stop.2)).tendsto.comp c2) fun n => by rw [hX]; exact hin n
  have d3 : ∀ n, Complex.exp ((o.Φ ∘ (unpack ∘ c.flank 0 ∘ pt)) (ζ n)) = y n := fun n => by
    refine coord_exp hS.chart (d1 n).1 ?_
    rw [(d1 n).2, hX]
    have h1 : c.flank 0 (pt (ζ n)) = packed (deck m (S (φ L (v n)))) := by
      show packedDeck 0 (c.C ((c.chord.part 0 c.stop).hydroChart (pt (ζ n)))) = _
      rw [(c5 n).1, hC.chart _ (hcl _ (hv1 n)), pd_packed, hrun _ (hv1 n)]
      simp [deck]
    show _ = pt (Complex.exp (unpack (c.flank 0 (pt (ζ n)))))
    rw [h1, N29_5Fin.packed_eq, N29_5Fin.unpack_pk, N29_5Fin.exp_deck]
  have d4 : cis o.w = cis (w o.time) := by
    refine tendsto_nhds_unique ?_ d2
    have h1 : Tendsto ζ atTop (𝓝[IGBlueprint.H] ((N53_3Fin.driver c : ℝ) : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨c4, .of_forall c3⟩
    have h2 := (Complex.continuous_exp.tendsto _).comp (a4.comp h1)
    exact h2.congr d3
  -- uniqueness
  have key := (hw.2.2 o.time).2.2.1 (o.w - m * fullTurn) (by
    rw [← d4]
    have := N45_1Fin.cis_turn (o.w - m * fullTurn) m
    rw [← this]; congr 1; ring) (by
    have h1 := N45_1Fin.impression_turn d o.time (o.w - m * fullTurn) m
    rw [show o.w - m * fullTurn + fullTurn * m = o.w by ring, b3] at h1
    rw [← N53_2Fin.deck_inj m h1]
    show _ = d.L (d.phys o.time)
    rw [hS.phys, hψ])
  rw [← key]; ring

end IGBlueprint.Lib.N53_4Fin
