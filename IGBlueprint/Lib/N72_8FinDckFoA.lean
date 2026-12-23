import IGBlueprint.Lib.N72_7FinKca
import IGBlueprint.Lib.N72_8FinDckVst

/-!
# Node 72.8, the deck lemma at the foot: the copy of the foot is visited first

`carryA`: `Kca.carryP` with the clause that the chart sends no real point to the pole.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Kca
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N72_5Fin (fr turn_fr)
open IGBlueprint.Lib.N72_7Fin.Fca (wall_cl clock_through clock_part tail_in tail_moves)
open IGBlueprint.Lib.N72_7Fin.Fkr
open IGBlueprint.Lib.N72_7Fin.Fnr (arF)
open QuantumZipper (H)

/-- **The foot from the picture near its copy**, with the pole clause. (ADAPTED COPY of `Kca.carryP`; only the pole clause is new.) -/
theorem carryA {p : ConeProfile} {S : N72_5Fin.WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} (hp : Fit p) (hcr : p.c = crit p.K) (hg : N72_3Fin.Good p x.1) (hs : N72_3Fin.shape p x (N72_3Fin.banks p x))
    (hd : N72_7Fin.Cur p S x d) (hC : Copied d) :
    ∃ N ∈ 𝓝 (realPt (1 + d.foot)), ∀ (g : HField) (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (Q v₀ v₁ σ₀ σ₁ : ℝ), (cp p.K g).trace ⊆ closure half →
      SpotP p (x.1.W (T p x.1)) d g φ e V O Q v₀ v₁ σ₀ σ₁ → φ '' closure half ⊆ N → (∀ A, OuterP (cp p.K g) Q v₁ A → WalkedP p.K S g Q A) →
        ∀ t ∈ Ioo (0 : ℝ) 1, (N72_3Fin.banks p x .right).run t = d.embed (realPt d.foot) → VisitN p S x d .right (N72_3Fin.banks p x .right) t := by
  obtain ⟨N₀, hN₀, n1, n2, n3⟩ := Fnr.small_nhd hg hd
  have hdw : translate (-1) (realPt (1 + d.foot)) = realPt d.foot := by
    show pt (((1 + d.foot : ℝ) : ℂ) + -1) = pt _; congr 1; push_cast; ring
  refine ⟨translate (-1) ⁻¹' N₀, dw_turn.cont.continuousAt.preimage_mem_nhds (by rw [hdw]; exact hN₀),
    fun g φ e V O Q v₀ v₁ σ₀ σ₁ hX h hN hW t ht e₀ => ?_⟩
  have hN' : dph φ '' closure half ⊆ N₀ := by rintro _ ⟨y, hy, rfl⟩; exact hN ⟨y, hy, rfl⟩
  obtain ⟨tu, cΦ, uΦ, la, fre, pf⟩ := down_of hp hcr hg hd n1 n2 n3 h hN'
  obtain ⟨A, hO, hAw⟩ := spot_outer hp hcr hd.root hC hX h
  obtain ⟨x₀, b', u', hb, hu, hperm, hG, Rh, Rs, κ₀, κ₁, κ, k0, k01, k1, k2, eC, ⟨c, hc, eT⟩, eL⟩ := hW A hO
  set θ := (Side.right).θ with hθ
  set G := shift (moveField hWin x₀ 0 (centeredOut (dual p.K) g)) (π * chi (dual p.K)) with hGd
  set R := Fot.cu (dual p.K) b' (Fot.up u' θ .left) G with hR
  have tF : N47_2Fin.Turn (fr x₀) := turn_fr x₀
  have tM := N47_2Fin.turn_translate x₀
  have cR := N17_2Window.continuous_run R
  have hκ : κ ∈ Ioo (0 : ℝ) 1 := ⟨(k0.trans k01).trans_lt k1, k2⟩
  have hQ : 0 < Q := h.extr.pos
  have cψ := dph_cht (spot_cht h)
  have ψQ : dph φ (realPt Q) = realPt d.foot := by show translate (-1) (φ (realPt Q)) = _; rw [h.foot, hdw]
  -- the chart
  set Φ := Fot.oc d (dph φ) with hΦ
  set a := arF x.1.W (T p x.1) (localCoord (dph φ ∘ exchange)) e with had
  have cf := cΦ.comp (tr_cht x₀)
  set f := Φ ∘ translate (x₀ : ℂ) with hf
  have fe : ∀ y, f y = d.embed (dph φ (fr x₀ y)) := fun _ => rfl
  have Rcl : R.trace ⊆ closure half := Rh.2.2
  have fR : ContinuousOn f R.trace := cf.cont.mono Rcl
  have mR : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → R.run t ∈ closure half := fun ht => Rcl ⟨_, ht, rfl⟩
  -- the bank
  set B := banks p x .right with hB
  have Bs : B.Simple := (hs.2.2.1.1.1 .right).1
  obtain ⟨t₀, ht₀, t₁, ht₁, B1, B2, B3⟩ := Fnr.bank_split hg hs hd
  have ett : t = t₀ := Bs (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht₀) (e₀.trans B1.symm)
  have hE : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1.2
  have wallB : ∀ y ∈ (d.walls .right).trace, d.embed y ∈ B.run '' Icc 0 t₀ := fun y hy => by
    rw [← N15_1.trace_part B le_rfl ht₀.1.le ht₀.2.le, B2, map_tr (hE.mono fun z hz => by obtain ⟨s, hs, rfl⟩ := hz; exact wall_cl hd.root hs)]
    exact ⟨y, hy, rfl⟩
  have lapB : ∀ y ∈ Icc (-1 : ℝ) d.foot, d.embed (realPt y) ∈ B.run '' Icc t₀ 1 := fun y hy => by
    have hft := hd.root.foot.1
    have c1 : ContinuousOn (fun u : ℝ => d.embed (realPt (d.foot + u * (-1 - d.foot)))) (Icc 0 1) :=
      hE.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn fun u _ => real_cl _
    obtain ⟨ω, hω⟩ := N62_7Fin.exists_clocked c1
    have h1 : d.embed (realPt y) ∈ (B.part t₀ t₁).trace := by
      rw [B3, hω.trace]
      have pos : 0 < d.foot + 1 := by linarith
      refine ⟨(d.foot - y) / (d.foot + 1), ⟨div_nonneg (by linarith [hy.2]) pos.le, (div_le_one pos).2 (by linarith [hy.1])⟩, ?_⟩
      show d.embed (realPt _) = _
      congr 2; field_simp; ring
    rw [N15_1.trace_part B ht₀.1.le ht₁.1 ht₁.2] at h1
    exact image_mono (Icc_subset_Icc le_rfl ht₁.2) h1
  -- the time of the foot
  have Tκ : fr x₀ (R.run κ) = realPt Q := by
    have h1 : ((R.part κ 1).map (fr x₀)).start = (linePiece Q 0).start := by rw [eL]
    rw [N53_2Fin.start_map_on tF.cont.continuousOn, N60_4Fin.part_start, (N59_1Fin.line_simple hQ.ne').2] at h1
    exact h1
  have fκ : f (R.run κ) = B.run t₀ := by rw [fe, Tκ, ψQ, B1]
  have Rκ : R.run κ = realPt (-Q⁻¹ - x₀) := back_pt hQ.ne' Tκ
  -- before the foot
  obtain ⟨η₁, hη₁, bef⟩ := tail_in tF.cont tF.inj Rs (k0.trans k01) k1 k2.le hc (r' := 0) ⟨le_rfl, zero_lt_one⟩ eT
    ⟨0, ⟨le_rfl, zero_le_one⟩, fun h1 => zero_ne_one (hO.1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h1)⟩
  have befA : ∀ s ∈ Ioo (κ - η₁) κ, fr x₀ (R.run s) ∈ A.trace := fun s hs => bef s hs
  have ne : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ κ → fr x₀ (R.run s) ≠ realPt Q := fun s hs hne e1 => hne (Rs hs (Ioo_subset_Icc_self hκ) (tF.inj (e1.trans Tκ.symm)))
  have befH : ∀ s ∈ Ioo (κ - η₁) κ, 0 ≤ s → R.run s ∈ half := fun s hs h0 => by
    have h1 : fr x₀ (R.run s) ∈ half := hO.2.2.1 ⟨befA s hs, fun e1 => ne s ⟨h0, (hs.2.trans hκ.2).le⟩ hs.2.ne e1⟩
    rw [← tF.image] at h1
    obtain ⟨y, hy, e1⟩ := h1
    rw [← tF.inj e1]; exact hy
  -- after the foot
  have aft : ∀ s ∈ Ico κ 1, ∃ u : ℝ, 0 < u ∧ u ≤ Q ∧ fr x₀ (R.run s) = realPt u ∧ R.run s = realPt (-u⁻¹ - x₀) := fun s hs => by
    have h1 : fr x₀ (R.run s) ∈ (linePiece Q 0).trace := by
      rw [← eL, map_tr tF.cont.continuousOn, N15_1.trace_part R hκ.1.le hκ.2.le le_rfl]; exact ⟨_, ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩, rfl⟩
    rw [N62_7Fin.Slit.line_trace, uIcc_of_ge hQ.le] at h1
    obtain ⟨u, hu', e1⟩ := h1
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hκ.1.le.trans hs.1, hs.2.le⟩
    have h2 : 0 < u := hu'.1.lt_of_ne fun e2 => by
      have h3 : fr x₀ (R.run s) = fr x₀ (R.run 1) := by
        rw [show R.run 1 = pole from Rh.2.1, ← e1, ← e2]
        show pt ((0 : ℝ) : ℂ) = exchange (translate (x₀ : ℂ) pole)
        rw [Complex.ofReal_zero]; exact (N3_2.exchange_exchange (pt 0)).symm.trans (congrArg exchange N33_1Fin.exchange_zero)
      exact hs.2.ne (Rs hsI ⟨zero_le_one, le_rfl⟩ (tF.inj h3))
    exact ⟨u, h2, hu'.2, e1.symm, back_pt h2.ne' e1.symm⟩
  -- the windows
  obtain ⟨ε, hε, P, -, l2, l3, l4⟩ := spot_line h
  have hline : ∃ ε > 0, ∀ y ∈ Icc (Q - ε) (Q + ε), dph φ (realPt y) ∈ realPt '' Ioo (-1) 0 := by
    obtain ⟨ε, hε, h1⟩ := h.line
    refine ⟨ε, hε, fun y hy => ?_⟩
    obtain ⟨r, hr, e1⟩ := h1 y hy
    exact ⟨r - 1, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by rw [dph_pt e1.symm]; show pt _ = pt _; push_cast; rfl⟩
  obtain ⟨α, hα, ρ, hρ, W, hWd, hWc, hWa, hlap⟩ := wind_walk hg hs hd cψ hQ ψQ hline tu h.flat x₀
  set b₀ := -Q⁻¹ - x₀ with hb₀
  have cF : Continuous fun s => fr x₀ (R.run s) := tF.cont.comp cR
  have cM : Continuous fun s => translate (x₀ : ℂ) (R.run s) := tM.cont.comp cR
  have opB : ∀ (y : ℂ) (δ : ℝ), IsOpen (pt '' ball y δ) := fun y δ => OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have n1' : ∀ᶠ s in 𝓝 κ, fr x₀ (R.run s) ∈ pt '' ball (Q : ℂ) ε :=
    cF.continuousAt.eventually_mem ((opB _ _).mem_nhds (by show fr x₀ (R.run κ) ∈ _; rw [Tκ]; exact ⟨_, mem_ball_self hε, rfl⟩))
  have n2' : ∀ᶠ s in 𝓝 κ, R.run s ∈ pt '' ball (b₀ : ℂ) ρ :=
    cR.continuousAt.eventually_mem ((opB _ _).mem_nhds (by rw [Rκ]; exact ⟨_, mem_ball_self hρ, rfl⟩))
  have n3' : ∀ᶠ s in 𝓝 κ, translate (x₀ : ℂ) (R.run s) ∈ O := cM.continuousAt.eventually_mem (h.opn.mem_nhds (by
    show translate (x₀ : ℂ) (R.run κ) ∈ _
    have h1 : translate (x₀ : ℂ) (realPt b₀) = realPt (-Q⁻¹) := by show pt ((b₀ : ℂ) + x₀) = pt _; congr 1; rw [hb₀]; push_cast; ring
    rw [Rκ, h1]; exact h.here))
  obtain ⟨η₂, hη₂, nn⟩ := Metric.eventually_nhds_iff.1 (n1'.and (n2'.and n3'))
  set η := min (min η₁ η₂) (min κ (1 - κ)) with hη
  have e1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e4 : η ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have e5 : η ≤ 1 - κ := (min_le_right _ _).trans (min_le_right _ _)
  set η' := min η (κ - κ₁) with hη'
  have e6 : η' ≤ η := min_le_left _ _
  have e3 : η' ≤ κ - κ₁ := min_le_right _ _
  have hηp : 0 < η' := lt_min (lt_min (lt_min hη₁ hη₂) (lt_min hκ.1 (by linarith))) (by linarith)
  have nw : ∀ s ∈ Ioo (κ - η') (κ + η'), _ := fun s hs => nn (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  -- the clock
  have thr : ∀ s ∈ Ioo κ (κ + η'), ∃ y ∈ Ioc (-1 : ℝ) d.foot, f (R.run s) = d.embed (realPt y) := fun s hs => by
    have hs1 : s < 1 := by linarith [hs.2]
    obtain ⟨u, u1, u2, u3, -⟩ := aft s ⟨hs.1.le, hs1⟩
    have u4 : u < Q := u2.lt_of_ne fun h1 => ne s ⟨(hκ.1.trans hs.1).le, hs1.le⟩ hs.1.ne' (by rw [u3, h1])
    obtain ⟨z, hz, h3⟩ := (nw s ⟨by linarith [hs.1], hs.2⟩).1
    rw [u3] at h3
    have h4 : z = (u : ℂ) := OnePoint.coe_injective h3
    rw [h4, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    have h5 : u ∈ Ioo (Q - ε) (Q + ε) := ⟨by linarith [hz.1], by linarith⟩
    obtain ⟨h6, h7⟩ := l4 _ h5
    have h8 : P u < P Q := l2 h5 ⟨by linarith, by linarith⟩ u4
    have h9 : dph φ (realPt u) = realPt (P u - 1) := by rw [dph_pt h6]; show pt _ = pt _; push_cast; rfl
    exact ⟨P u - 1, ⟨by linarith [h7.1], by linarith⟩, by rw [fe, u3, h9]⟩
  have through : ∀ s ∈ Ioo κ (κ + η'), f (R.run s) ∈ B.run '' Icc t₀ 1 := fun s hs => by
    obtain ⟨y, hy, h1⟩ := thr s hs
    rw [h1]; exact lapB _ ⟨hy.1.le, hy.2⟩
  obtain ⟨δ, hδ, hδη, hI, σ, s1, s2, s3, s4⟩ := clock_through Bs fR hκ ht₀ hηp
    (fun s hs s' hs' e6 => Rs hs hs' (cf.inj (mR hs) (mR hs') e6)) fκ
    (fun s hs => by rw [fe]; exact wallB _ (hAw _ (befA s ⟨by linarith [hs.1], hs.2⟩))) through
  have sub : ∀ s ∈ Icc (κ - δ) (κ + δ), s ∈ Ioo (κ - η') (κ + η') := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have mκ : κ ∈ Icc (κ - δ) (κ + δ) := ⟨by linarith, by linarith⟩
  have piece : (R.part (κ - δ) (κ + δ)).map f = B.part (σ (κ - δ)) (σ (κ + δ)) :=
    clock_part fR (hI ⟨le_rfl, by linarith⟩).1.le (by linarith) (hI ⟨by linarith, le_rfl⟩).2.le s1 s2.monotoneOn fun s hs => (s4 s hs).2
  -- the points on the line
  have fin : ∀ s ∈ Icc κ (κ + δ), ∃ u : ℝ, 0 < u ∧ u ≤ Q ∧ R.run s = realPt (-u⁻¹ - x₀) := fun s hs => by
    obtain ⟨u, u1, u2, -, u4⟩ := aft s ⟨hs.1, by linarith [hs.2]⟩
    exact ⟨u, u1, u2, u4⟩
  have lowI : ∀ s ∈ Icc κ (κ + δ), s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨hκ.1.le.trans hs.1, by linarith [hs.2]⟩
  have low : ∀ s ∈ Icc κ (κ + δ), ∃ y : ℝ, value (R.run s) = y := fun s hs => by
    obtain ⟨u, -, -, u3⟩ := fin s hs; exact ⟨_, by rw [u3]; rfl⟩
  have fin' : ∀ s ∈ Icc κ (κ + δ), R.run s = realPt (value (R.run s)).re := fun s hs => by
    obtain ⟨u, -, -, u3⟩ := fin s hs; rw [u3]; rfl
  have dec : StrictAntiOn (fun s => (value (R.run s)).re) (Icc κ (κ + δ)) := by
    have c1 : ContinuousOn (fun s => (value (R.run s)).re) (Icc κ (κ + δ)) := fun s hs =>
      (Complex.continuous_re.continuousAt.comp ((WindSwap.continuousAt_value (by rw [fin' s hs]; exact OnePoint.coe_ne_infty _)).comp cR.continuousAt)).continuousWithinAt
    have i1 : InjOn (fun s => (value (R.run s)).re) (Icc κ (κ + δ)) := fun s hs s' hs' h1 =>
      Rs (lowI s hs) (lowI s' hs') (by rw [fin' s hs, fin' s' hs']; exact congrArg realPt h1)
    rcases c1.strictMonoOn_of_injOn_Icc' (by linarith) i1 with h1 | h1
    · exfalso
      have m2 : κ + δ ∈ Icc κ (κ + δ) := ⟨by linarith, le_rfl⟩
      have h2 : (value (R.run κ)).re < (value (R.run (κ + δ))).re := h1 ⟨le_rfl, by linarith⟩ m2 (by linarith)
      obtain ⟨u, u1, u2, u3⟩ := fin _ m2
      rw [Rκ, u3] at h2
      have h3 : -Q⁻¹ - x₀ < -u⁻¹ - x₀ := h2
      have h4 : Q⁻¹ ≤ u⁻¹ := inv_anti₀ u1 u2
      linarith
    · exact h1
  have upH : ∀ s ∈ Ico (κ - δ) κ, value (R.run s) ∈ H := fun s hs => by
    obtain ⟨z, hz, h1⟩ := befH s ⟨by linarith [hs.1], hs.2⟩ (by linarith [hs.1])
    rw [← h1]; exact hz
  have cal := line_cal (Φ := f) (a := fun z => a (z + x₀)) Rs Rh Bs hδ hI s1 s2 s4 hα hWd hWc hWa hlap upH low (fun o ho o' ho' hlt => dec ho ho' hlt)
    (by rw [Rκ]; rfl) (fun s hs => by
      obtain ⟨z, hz, h1⟩ := (nw s (sub s hs)).2.1
      rw [← h1, ← dist_eq_norm]; exact hz)
  -- the passage
  have lt1 : σ (κ - δ) < t := by rw [ett, ← s3]; exact s2 ⟨le_rfl, by linarith⟩ mκ (by linarith)
  have lt2 : t < σ (κ + δ) := by rw [ett, ← s3]; exact s2 mκ ⟨by linarith, le_rfl⟩ (by linarith)
  have hV : V ≤ hWin := fun z hz => by
    have h1 : pt z ∈ O ∩ half := h.win ▸ ⟨z, hz, rfl⟩
    show z ∈ points hWin
    rw [N4_1.points_hWin]; exact N17_2Chart.mem_half.1 h1.2
  have free : ∀ y t' : ℝ, f (realPt y) ≠ realPt t' := fun y t' h1 => fre _ (tF.maps' (real_cl y)) ⟨t', h1.symm⟩
  have endp : ∃ y ∈ Ioc (-1 : ℝ) d.foot, B.run (σ (κ + δ)) = d.embed (realPt y) := by
    obtain ⟨y, hy, h1⟩ := thr (κ + δ) ⟨by linarith, by linarith⟩
    exact ⟨y, hy, (s4 _ ⟨by linarith, le_rfl⟩).2.trans h1⟩
  have einc : ∀ s ∈ Icc (κ - δ) (κ + δ), f (R.run s) ∈ d.embed '' half → R.run s ∈ half := fun s hs h1 => by
    rcases lt_or_ge s κ with h2 | h2
    · exact befH s ⟨by linarith [hs.1], h2⟩ (by linarith [hs.1])
    · exfalso
      obtain ⟨y, h3⟩ : ∃ y : ℝ, f (R.run s) = d.embed (realPt y) := by
        rcases h2.eq_or_lt with h4 | h4
        · exact ⟨d.foot, by rw [← h4, fκ, B1]⟩
        · obtain ⟨y, -, h5⟩ := thr s ⟨h4, by linarith [hs.2]⟩
          exact ⟨y, h5⟩
      rw [h3] at h1
      exact emb_real hg hd.rcd y h1
  have npole : ∀ y : ℝ, f (realPt y) ≠ pole := fun y h1 => by
    have h2 := tF.maps' (real_cl y)
    have h3 := n1 _ (hN' ⟨_, h2, rfl⟩) (cl_maps cψ.cont cψ.up h2)
    rw [show d.embed (dph φ (fr x₀ (realPt y))) = pole from h1] at h3
    exact not_disc h3
  have lf : Lift H (localCoord f) (fun z => a (z + x₀)) := by
    refine ⟨la.1.comp (by fun_prop) (tr_H x₀), fun z hz => ?_⟩
    rw [show localCoord f = fun z => localCoord Φ (z + x₀) from rfl, deriv_comp_add_const]
    exact la.2 _ (tr_H x₀ hz)
  refine ⟨σ (κ - δ), ⟨(s4 _ ⟨le_rfl, by linarith⟩).1.1, lt1⟩, σ (κ + δ), ⟨lt2, (s4 _ ⟨by linarith, le_rfl⟩).1.2⟩, endp, f '' half, f, fun z => a (z + x₀), b',
    Fot.up u' θ .left, translate (x₀ : ℂ) ⁻¹' O, tw x₀ V, G, ⟨cht_ext cf, rfl, rfl⟩, cf.up.image_subset, ?_, lf, hb, hu, hperm,
    fun y _ t' h1 => absurd h1 (free y t'), fun y t' h1 => absurd h1 (free y t'), ⟨trivial, npole⟩, h.opn.preimage tM.cont, ?_, hG, field_walk x₀ cΦ uΦ la.1 hV h.field pf, u'.length, ?_, ?_,
    κ₀, ⟨k0, by linarith⟩, κ - δ, ⟨by linarith, by linarith⟩, κ + δ, ⟨by linarith, by linarith⟩, ?_, ?_, piece, einc, cal⟩
  · rw [hf, image_comp, tM.image]; exact uΦ
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : pt (z + x₀) ∈ O ∩ half := h.win ▸ ⟨_, hz.2, rfl⟩
      exact ⟨h1.1, ⟨z, hz.1, rfl⟩⟩
    · rintro ⟨h1, ⟨z, hz, rfl⟩⟩
      have h2 : pt (z + x₀) ∈ onSphere V := by rw [h.win]; exact ⟨h1, ⟨_, tr_H x₀ hz, rfl⟩⟩
      obtain ⟨z', hz', h3⟩ := h2
      exact ⟨z, ⟨hz, by rw [mem_preimage, ← OnePoint.coe_injective h3]; exact hz'⟩, rfl⟩
  · simp [Fot.up]
  · intro i hi
    have h1 : i = foreverTurn θ .left := by simpa [Fot.up] using hi
    rw [h1, add_sub_cancel_right]; rfl
  · have h1 : (Fot.up u' θ .left).take u'.length = u' := by simp [Fot.up]
    rw [h1]; exact eC
  · rw [N15_1.trace_part _ (by linarith) (by linarith) (by linarith)]
    rintro _ ⟨s, hs, rfl⟩
    exact (nw s (sub s hs)).2.2

end IGBlueprint.Lib.N72_8Fin.Dck
