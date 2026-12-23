import IGBlueprint.Lib.N50_2FinGbr

/-!
# Node 50.2, `LaterStep`: the period of the lower disk

`low_rel`: the turn of the lower disk, the lift of the map between the two charts, the lift of the common disk and the lift of the logarithm at the target
differ by one multiple `n` of the period, and `n` is the value of the deviation of the arguments (`dev`) along the right wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (br ar0)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (pk)

/-- The lift of a composition. -/
theorem pl_comp {U S : Set ℂ} {f g : ℂ → ℂ} {L M : ℂ → ℂ → ℝ} (hL : PairLift U f L) (hM : PairLift S g M) (hg : ContinuousOn g S) (hm : MapsTo g S U)
    (hi : InjOn g S) : PairLift S (fun z => f (g z)) fun z w => L (g z) (g w) + M z w := by
  refine ⟨(hL.1.comp (f := fun p : ℂ × ℂ => (g p.1, g p.2)) ((hg.comp continuousOn_fst fun p hp => hp.1).prodMk
    (hg.comp continuousOn_snd fun p hp => hp.2.1)) fun p hp => ⟨hm hp.1, hm hp.2.1, fun e => hp.2.2 (hi hp.1 hp.2.1 e)⟩).add hM.1, fun z hz w hw hzw => ?_⟩
  have hne : g z ≠ g w := fun e => hzw (hi hz hw e)
  obtain ⟨k1, k2⟩ := hL.2 _ (hm hz) _ (hm hw) hne
  obtain ⟨k3, k4⟩ := hM.2 z hz w hw hzw
  refine ⟨?_, by show L (g z) (g w) + M z w = L (g w) (g z) + M w z; rw [k2, k4]⟩
  have h1 := N47_2FinLaw.argMul k1 k3
  rwa [div_mul_div_cancel₀ (sub_ne_zero.2 hne.symm)] at h1

theorem pl_congr {S : Set ℂ} {f g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift S f L) (c : ℂ) (e : ∀ z ∈ S, g z = f z + c) : PairLift S g L :=
  ⟨h.1, fun z hz w hw hzw => by rw [e z hz, e w hw, add_sub_add_right_eq_sub]; exact h.2 z hz w hw hzw⟩

variable {d : Host} {F : SphereMap} {C : Chamber} {Z : BankPair} {Φ : SphereMap} {ζ : ℂ → ℂ} {j : ℤ} {δ : ℝ} {P Lz ρ : ℂ → ℂ → ℝ}

/-- One multiple of the period for the lower disk. -/
theorem low_int (S : Site d) (R : resolved d) (hF : Fra d F C) (hL : Lat d F C Z Φ ζ j) (hP : Pdt d δ P) (hLz : PairLift (closure H \ {0}) ζ Lz)
    (hρ : PairLift (closure H) (Rch F) ρ) :
    ∃ n : ℤ, ∀ z ∈ Hpl δ, ∀ w ∈ Hpl δ, z ≠ w → d.V.turn (Pw d z) (Pw d w) + P z w = Lz (Rch F z) (Rch F w) + ρ z w + n * (2 * π) := by
  have hcl := Hpl_cl δ
  have h0 : MapsTo (Pw d) (Hpl δ) (closure H \ {0}) := by
    rintro z (hz | ⟨x, h1, h2, rfl⟩)
    · have h3 := Pw_mem S R hz
      exact ⟨subset_closure h3, N43_5Fin.ne_zero_of_H h3⟩
    · obtain ⟨k1, k2⟩ := hP.real x h1 h2
      rw [k1]; exact ⟨real_cl' _, Complex.ofReal_ne_zero.2 k2.ne'⟩
  have hc : ContinuousOn (Pw d) (Hpl δ) := fun z hz => by
    have h3 : ContinuousWithinAt (Pw d) (closure H) z :=
      ContinuousAt.comp_continuousWithinAt (g := value) (f := Qw d) (N4_5.continuousAt_value (hP.fin z hz)) (Qw_cont S R z (hcl hz))
    exact h3.mono hcl
  have hi : InjOn (Pw d) (Hpl δ) := fun z hz w hw e => hL.pinj hF (hcl hz) (hcl hw) (hP.fin z hz) (hP.fin w hw) e
  have k1 : PairLift (Hpl δ) (fun z => ζ (Rch F z)) fun z w => d.V.turn (Pw d z) (Pw d w) + P z w :=
    pl_congr (pl_comp S.walls.1.1.2.2.2.2 hP.pair hc h0 hi) (j * (2 * π * Complex.I)) fun z hz => hL.comH (hcl hz) (hP.fin z hz)
  have k2 : PairLift (Hpl δ) (fun z => ζ (Rch F z)) fun z w => Lz (Rch F z) (Rch F w) + ρ z w :=
    pl_comp hLz (N27_3Fin.pairLift_mono hρ hcl) (hF.rcont.mono hcl) (fun z hz => hL.rmem hF (hcl hz)) (hF.rinj.mono hcl)
  exact pair_int (Hpl_sub δ) hcl k1 k2

/-- **The points of time of the right wall on the side of the lower disk.** -/
theorem low_time (S : Site d) (R : resolved d) (hL : Lat d F C Z Φ ζ j) (hP : Pdt d δ P) (hA : ∀ s, Wpa (wal d s)) {s₀ : ℝ}
    (he : d.V.entry = pt (pk ((wal d .right).pos s₀))) : ∃ σ : ℝ → ℝ, σ 0 = s₀ ∧ ContinuousOn σ (Ico 0 δ) ∧ (∀ x ∈ Ioo 0 δ, s₀ < σ x) ∧
      StrictMonoOn σ (Ioo 0 δ) ∧ (∀ x ∈ Ioo 0 δ, ζ (Rch F x) = (wal d .right).pos (σ x) + j * (2 * π * Complex.I)) ∧
      ∀ x ∈ Ioo 0 δ, d.V.liftMap (Pw d x) = (wal d .right).pos (σ x) := by
  have _ := R
  have hv := S.walls.1.1
  obtain ⟨hOK, τ, _, W⟩ := N29_7Fin.exists_walls (hA .right).line (hA .left).line hv S.walls.1.2.2
  have hτ : Tendsto τ (𝓝[>] 0) (𝓝 s₀) := by
    refine (N29_9Fin.line_embedding (hA .right).line).isEmbedding.tendsto_nhds_iff.2 ?_
    have h1 : Tendsto (fun y : ℝ => d.V.chart (pt (y : ℂ))) (𝓝[>] 0) (𝓝 d.V.entry) := by
      refine (hv.2.2.1 (pt 0) (N57_2Fin.clH_half zero_cl)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun y => N57_2Fin.clH_half (real_cl' y)⟩)
      have h2 : Continuous fun y : ℝ => pt (y : ℂ) := OnePoint.continuous_coe.comp Complex.continuous_ofReal
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Complex.ofReal_zero] at h3
    have h4 : ∀ y ∈ Ioi (0:ℝ), d.V.chart (pt (y : ℂ)) = pt (pk ((wal d .right).pos (τ y))) := fun y hy => by
      rw [hOK.chart y ⟨real_cl' y, Complex.ofReal_ne_zero.2 (ne_of_gt hy)⟩, W.right y hy]
    have h5 : Tendsto (fun y : ℝ => pt (pk ((wal d .right).pos (τ y)))) (𝓝[>] 0) (𝓝 (pt (pk ((wal d .right).pos s₀)))) := by
      rw [← he]
      exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using h4 y hy)
    have h6 : Tendsto (fun y : ℝ => pk ((wal d .right).pos (τ y))) (𝓝[>] 0) (𝓝 (pk ((wal d .right).pos s₀))) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h5
    have h7 := (N29_5Fin.continuousOn_unpk _ (N29_5Fin.pk_mem ((wal d .right).pos s₀))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h6, Eventually.of_forall fun y => N29_5Fin.pk_mem _⟩)
    simpa only [Function.comp_def, N29_5Fin.unpk_pk] using h7
  have hlt : ∀ y ∈ Ioi (0:ℝ), s₀ < τ y := fun y hy => by
    have hy' : 0 < y / 2 := half_pos hy
    refine lt_of_le_of_lt ?_ (W.rm hy' hy (half_lt_self hy))
    refine le_of_tendsto hτ ?_
    filter_upwards [Ioo_mem_nhdsGT hy'] with x hx using (W.rm hx.1 hy' hx.2).le
  have hr : ∀ x ∈ Ioo 0 δ, d.V.liftMap (Pw d x) = (wal d .right).pos (τ (Pw d x).re) := fun x hx => by
    obtain ⟨k1, k2⟩ := hP.real x hx.1 hx.2
    rw [k1, W.right _ k2, Complex.ofReal_re]
  set σ : ℝ → ℝ := fun x => if x ≤ 0 then s₀ else τ (Pw d x).re with hσ
  have hσ' : ∀ x, 0 < x → σ x = τ (Pw d x).re := fun x hx => ite_eq_right (not_le.2 hx)
  have hσ0 : σ 0 = s₀ := ite_eq_left le_rfl
  refine ⟨σ, hσ0, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx.1.eq_or_lt with rfl | h1
    · have h2 : Tendsto σ (𝓝[>] 0) (𝓝 s₀) := (hτ.comp hP.lim).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy using (hσ' y hy).symm)
      show Tendsto σ (𝓝[Ico 0 δ] 0) (𝓝 (σ 0))
      rw [hσ0]
      refine Tendsto.mono_left ?_ (nhdsWithin_mono (0:ℝ) (show Ico 0 δ ⊆ insert 0 (Ioi 0) from fun y hy => hy.1.eq_or_lt.imp Eq.symm id))
      rw [nhdsWithin_insert, tendsto_sup]
      exact ⟨by rw [tendsto_pure_left]; intro s hs; rw [hσ0]; exact mem_of_mem_nhds hs, h2⟩
    · have h3 : ContinuousAt (fun x : ℝ => τ (Pw d x).re) x :=
        ContinuousAt.comp (g := τ) (f := fun x : ℝ => (Pw d x).re) ((W.rc _ (hP.real x h1 hx.2).2).continuousAt (Ioi_mem_nhds (hP.real x h1 hx.2).2))
          ((hP.cont x ⟨h1, hx.2⟩).continuousAt (isOpen_Ioo.mem_nhds ⟨h1, hx.2⟩))
      refine (h3.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds h1] with y hy using (hσ' y hy).symm
  · rw [hσ' x hx.1]; exact hlt _ (hP.real x hx.1 hx.2).2
  · rw [hσ' x hx.1, hσ' y hy.1]
    exact W.rm (hP.real x hx.1 hx.2).2 (hP.real y hy.1 hy.2).2 (hP.mono hx hy hxy)
  · rw [hσ' x hx.1, hL.comH (real_cl' x) (hP.fin _ (.inr ⟨x, hx.1, hx.2, rfl⟩)), hr x hx]
  · rw [hσ' x hx.1]; exact hr x hx

/-- **The multiple of the period is the deviation along the right wall.** -/
theorem low_rel {W : Side → ℝ → ℂ} {t : Side → ℝ} {s₀ : ℝ} {v : ℝ → ℂ} {tt : ℝ → ℝ} (S : Site d) (R : resolved d) (hF : Fra d F C)
    (hL : Lat d F C Z Φ ζ j) (hP : Pdt d δ P) (hA : ∀ s, Wpa (wal d s)) (hLz : PairLift (closure H \ {0}) ζ Lz) (hρ : Crd W t (Rch F) ρ)
    (K : Wlk d F Φ ζ j (W .right) (t .right) s₀ v tt) :
    ∃ n : ℤ, (∀ z ∈ Hpl δ, ∀ w ∈ Hpl δ, z ≠ w → d.V.turn (Pw d z) (Pw d w) + P z w = Lz (Rch F z) (Rch F w) + ρ z w + n * (2 * π)) ∧
      ∀ s s', s < s' → s' ≤ s₀ → dev (wal d .right) (W .right) Lz (tt s) s s' (v s) (v s') = n * (2 * π) := by
  obtain ⟨n, hn⟩ := low_int S R hF hL hP hLz hρ.pair
  obtain ⟨σ, σ0, σc, σm, σs, σζ, σV⟩ := low_time S R hL hP hA K.ent
  refine ⟨n, hn, fun s s' h h' => ?_⟩
  set y : ℝ := δ / 2 with hy
  have hy0 : 0 < y := half_pos hP.pos
  have hyδ : y < δ := half_lt_self hP.pos
  have hsub : Icc 0 y ⊆ Ico 0 δ := fun x hx => ⟨hx.1, hx.2.trans_lt hyδ⟩
  have hsub' : ∀ x ∈ Ioc 0 y, x ∈ Ioo 0 δ := fun x hx => ⟨hx.1, hx.2.trans_lt hyδ⟩
  have hym : y ∈ Ioo 0 δ := ⟨hy0, hyδ⟩
  rw [K.same hLz (hA .right) hF.rcont (fun z hz => hL.rmem hF hz) h h' hy0 σ0 (σc.mono hsub) (fun x hx => σm x (hsub' x hx)) fun x hx => σζ x (hsub' x hx)]
  -- the secants from the leaving point
  have h1 : ∀ x ∈ Ioo 0 y, (wal d .right).arg (σ x) (σ y) = Lz (Rch F x) (Rch F y) + ρ x y + n * (2 * π) := fun x hx => by
    have hx' : x ∈ Ioo 0 δ := ⟨hx.1, hx.2.trans hyδ⟩
    have k1 := hn x (.inr ⟨x, hx'.1, hx'.2, rfl⟩) y (.inr ⟨y, hy0, hyδ, rfl⟩) fun e => hx.2.ne (Complex.ofReal_injective e)
    rw [hP.zero x y hx'.1 hx'.2 hy0 hyδ hx.2.ne, add_zero] at k1
    obtain ⟨a1, a2⟩ := hP.real x hx'.1 hx'.2
    obtain ⟨b1, b2⟩ := hP.real y hy0 hyδ
    have k2 := S.walls.2.1 (σ x) (by rw [show (incidentPair d.k (d.b.walls d.j) .left).1.I = univ from (hA .right).I]; trivial) (σ y)
      (by rw [show (incidentPair d.k (d.b.walls d.j) .left).1.I = univ from (hA .right).I]; trivial) (σs hx' hym hx.2) (Pw d x).re
      (by show (0:ℝ) < 1 * (Pw d x).re; linarith) (Pw d y).re (by show (0:ℝ) < 1 * (Pw d y).re; linarith) (by rw [← a1]; exact σV x hx')
      (by rw [← b1]; exact σV y hym)
    rw [← a1, ← b1, k1] at k2
    refine k2.trans ?_
    show _ + (0:ℝ) = _
    rw [add_zero]
  have hR0 : ContinuousWithinAt (fun x : ℝ => Rch F x) (Ioi 0) 0 := by
    have k1 : ContinuousWithinAt (Rch F) (closure H) ((0:ℝ):ℂ) := hF.rcont _ (real_cl' 0)
    exact k1.comp (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousWithinAt fun x _ => real_cl' x
  have h0y : Rch F ((0:ℝ):ℂ) ≠ Rch F y := fun e => hy0.ne (Complex.ofReal_injective (hF.rinj (real_cl' 0) (real_cl' y) e))
  have h2 : (wal d .right).arg s₀ (σ y) = Lz (Rch F ((0:ℝ):ℂ)) (Rch F y) + ρ ((0:ℝ):ℂ) y + n * (2 * π) := by
    have l1 : Tendsto (fun x : ℝ => (wal d .right).arg (σ x) (σ y)) (𝓝[>] 0) (𝓝 ((wal d .right).arg s₀ (σ y))) := by
      have c1 : ContinuousWithinAt σ (Ioo 0 δ) 0 := (σc 0 ⟨le_rfl, hP.pos⟩).mono Ioo_subset_Ico_self
      have c2 : ContinuousWithinAt (Function.uncurry (wal d .right).arg) (secantDomain univ) (σ 0, σ y) :=
        (hA .right).sec.1 _ ⟨mem_univ _, mem_univ _, by rw [σ0]; exact σm y hym⟩
      have c3 : ContinuousWithinAt (fun x : ℝ => (wal d .right).arg (σ x) (σ y)) (Ioo 0 y) 0 :=
        ContinuousWithinAt.comp (f := fun x : ℝ => (σ x, σ y)) c2 ((c1.mono (Ioo_subset_Ioo_right hyδ.le)).prodMk continuousWithinAt_const) fun x hx =>
          ⟨mem_univ _, mem_univ _, σs ⟨hx.1, hx.2.trans hyδ⟩ hym hx.2⟩
      have c4 := c3.tendsto
      rw [σ0] at c4
      exact c4.mono_left (by rw [← nhdsWithin_Ioo_eq_nhdsGT hy0])
    have l2 : Tendsto (fun x : ℝ => Lz (Rch F x) (Rch F y) + ρ x y + n * (2 * π)) (𝓝[>] 0) (𝓝 (Lz (Rch F ((0:ℝ):ℂ)) (Rch F y) + ρ ((0:ℝ):ℂ) y + n * (2 * π))) := by
      refine (Tendsto.add ?_ ?_).add_const _
      · have c2 : ContinuousWithinAt (Function.uncurry Lz) {z | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧ z.1 ≠ z.2} (Rch F ((0:ℝ):ℂ), Rch F y) :=
          hLz.1 _ ⟨hL.rmem hF (real_cl' 0), hL.rmem hF (real_cl' y), h0y⟩
        have c3 : ContinuousWithinAt (fun x : ℝ => Lz (Rch F x) (Rch F y)) (Ioo 0 y) 0 :=
          ContinuousWithinAt.comp (f := fun x : ℝ => (Rch F x, Rch F y)) c2 ((hR0.mono fun x hx => hx.1).prodMk continuousWithinAt_const) fun x hx =>
            ⟨hL.rmem hF (real_cl' x), hL.rmem hF (real_cl' y), fun e => hx.2.ne (Complex.ofReal_injective (hF.rinj (real_cl' x) (real_cl' y) e))⟩
        exact c3.tendsto.mono_left (by rw [← nhdsWithin_Ioo_eq_nhdsGT hy0])
      · have c2 : ContinuousWithinAt (Function.uncurry ρ) {z | z.1 ∈ closure H ∧ z.2 ∈ closure H ∧ z.1 ≠ z.2} (((0:ℝ):ℂ), (y:ℂ)) :=
          hρ.pair.1 _ ⟨real_cl' 0, real_cl' y, fun e => hy0.ne (Complex.ofReal_injective e)⟩
        have c3 : ContinuousWithinAt (fun x : ℝ => ρ x y) (Ioo 0 y) 0 :=
          ContinuousWithinAt.comp (f := fun x : ℝ => ((x:ℂ), (y:ℂ))) c2 (Complex.continuous_ofReal.continuousWithinAt.prodMk continuousWithinAt_const) fun x hx =>
            ⟨real_cl' x, real_cl' y, fun e => hx.2.ne (Complex.ofReal_injective e)⟩
        exact c3.tendsto.mono_left (by rw [← nhdsWithin_Ioo_eq_nhdsGT hy0])
    exact tendsto_nhds_unique l1 (l2.congr' (by filter_upwards [Ioo_mem_nhdsGT hy0] with x hx using (h1 x hx).symm))
  have h3 := hρ.arg .right y (real_cl' y) (Complex.ofReal_ne_zero.2 hy0.ne') fun r hr => K.off r hr y (real_cl' y) (Complex.ofReal_ne_zero.2 hy0.ne')
  rw [N47_2FinLaw.ar0_pos hy0, zero_add] at h3
  rw [Complex.ofReal_zero] at h2
  unfold dev
  rw [h2, h3]; ring

end IGBlueprint.Lib.N50_2Fin
