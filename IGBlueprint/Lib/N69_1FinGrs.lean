import IGBlueprint.Lib.N69_1FinGer

/-!
# Node 69.1: `GermStep`

`early`: an early common point of the banks. `germStep_of`: `GermStep`, from `N56_9Fin.Used66_3`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd pos)
open IGBlueprint.Lib.N64_3Fin (Good)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N48_4Fin (sgn law_signed)
open IGBlueprint.Lib.N69_4Fin (low_part)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)

local notation "I" => unitInterval

variable {K θ : ℝ} {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {m n : ℤ} {b T T' : ℝ} {κ : Side → ℝ → ℝ} {ϑ : ℝ → ℂ}

theorem Mid.trn (M : Mid a c ϑ) (ha : ProperLine a.pos) (hc : ProperLine c.pos) (n : ℤ) : Mid (trn n a) (trn n c) (deck n ∘ ϑ) := by
  have hi : ∀ {z w : ℂ}, deck n z = deck n w → z = w := fun h => by simpa [deck] using h
  have hr : ∀ {f : ℝ → ℂ} {z : ℂ}, z ∉ range f → deck n z ∉ range (deck n ∘ f) := fun h ⟨t, e⟩ => h ⟨t, hi e⟩
  refine ⟨N29_2.properLine_deck M.lk n, N40_4Fin.below_shift ha M.lk M.ak n, N40_4Fin.below_shift M.lk hc M.kc n, fun x₁ x₂ hx => ?_⟩
  obtain ⟨x, h, h1, h2⟩ := M.fr x₁ x₂ hx
  exact ⟨x, h, hr h1, hr h2⟩

/-- **An early contact**, as far to the left as we like. -/
theorem Grm.early (G : Grm u Z X a c m b T T' κ) (hX : X.finish = pt 0) (B : ℝ) :
    ∃ x τ, Ecn Z T x τ ∧ (a.pos (κ .right (τ .right))).re < B := by
  have hO := G.occ
  have W := G.wk
  have H := G.pr
  have hTT : ∀ {t}, t ∈ Ioo 0 T → t ∈ Ioo 0 T' := fun ht => ⟨ht.1, ht.2.trans_le G.TT⟩
  have T0 := G.T0
  have hm0 : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  obtain ⟨R, hR⟩ := (H.la.lo.eventually_lt_atBot B).exists_forall_of_atBot
  obtain ⟨t₁, ht₁, e₁⟩ := G.dwn .right _ (hTT hm0) (min R (κ .right (T/2)) - 1) (by linarith [min_le_right R (κ .right (T/2))])
  have h1 : t₁ < T / 2 := ((G.km .right).lt_iff_lt ht₁ (hTT hm0)).1 (by rw [e₁]; linarith [min_le_right R (κ .right (T/2))])
  have hB : ∀ t ∈ Ioo 0 t₁, (a.pos (κ .right t)).re < B := fun t ht => hR _ (by
    have := G.km .right ⟨ht.1, ht.2.trans ht₁.2⟩ ht₁ ht.2
    rw [e₁] at this; linarith [min_le_left R (κ .right (T/2))])
  have k0 := ht₁.1
  have k2 : t₁ < 1 := ht₁.2.trans G.T1
  have r0 : ∀ s, (Z s).run 0 = pt 0 := fun s => ((hO.1.1.1 s).2.1).trans hX
  have hk : IsClosed ((Z .right).run '' Icc t₁ 1) := (isCompact_Icc.image (N60_4Fin.run_cont _)).isClosed
  have hk0 : (Z .left).run 0 ∈ ((Z .right).run '' Icc t₁ 1)ᶜ := by
    rintro ⟨t, ht, e⟩
    have := W.simple .right ⟨k0.le.trans ht.1, ht.2⟩ mem0 (e.trans ((r0 _).trans (r0 _).symm))
    linarith [ht.1]
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 ((N60_4Fin.run_cont (Z .left)).continuousAt.eventually (hk.isOpen_compl.mem_nhds hk0))
  obtain ⟨_, ⟨t, ht, rfl⟩, hc⟩ := hO.2.2.2.2.2.2 (min (δ/2) t₁) ⟨lt_min (by linarith) k0, (min_le_right _ _).trans_lt k2⟩
  obtain ⟨t', ht', e⟩ := hc.2
  have ht2 : t < t₁ := ht.2.trans_le (min_le_right _ _)
  have q1 : t' < t₁ := by
    by_contra h
    refine h4 (y := t) ?_ ⟨t', ⟨not_lt.1 h, ht'.2⟩, e⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    linarith [ht.2, min_le_left (δ/2) t₁]
  have q0 : 0 < t' := ht'.1.lt_of_ne fun h => by
    have := W.simple .left ⟨ht.1.le, (ht2.trans k2).le⟩ mem0 (e.symm.trans (by rw [← h, r0, r0]))
    linarith [ht.1]
  exact ⟨(Z .left).run t, fun s => s.select t t', ⟨hc, fun s => by cases s; exacts [⟨ht.1, (by linarith : t < T)⟩, ⟨q0, (by linarith : t' < T)⟩],
    fun s => by cases s; exacts [rfl, e]⟩, hB t' ⟨q0, q1⟩⟩

theorem Grm.half (G : Grm u Z X a c m b T T' κ) {s : Side} {t : ℝ} (ht : t ∈ Ioo 0 T) : (Z s).run t ∈ half := by
  obtain ⟨h1, h2⟩ := G.run s t ⟨ht.1, ht.2.trans_le G.TT⟩
  rw [h2]; exact ⟨_, (lg_mm G.hu h1).1, rfl⟩

theorem Grm.common (G : Grm u Z X a c m b T T' κ) {x : Sph} {τ : Side → ℝ} (hx : Ecn Z T x τ) : x ∈ commonInterior Z := by
  have W := G.wk
  refine ⟨⟨hx.con, hx.run .left ▸ G.half (hx.mem .left)⟩, fun s => ⟨hx.run s ▸ run_mem _ (G.II (hx.mem s)), disjoint_left.2 fun q hq hq' => ?_⟩⟩
  have h1 := G.II (hx.mem s)
  unfold Curve.through at hq
  rw [← hx.run s, N15_1.firstTime_run (W.simple s) h1, N15_1.openTrace_part' (W.simple s) le_rfl (hx.mem s).1 h1.2] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  rw [N1_1.isOpen_half.frontier_eq] at hq'
  exact hq'.2 (G.half ⟨ht.1, ht.2.trans (hx.mem s).2⟩)

theorem Grm.meet (G : Grm u Z X a c m b T T' κ) {x : Sph} {τ : Side → ℝ} (hx : Ecn Z T x τ) :
    Fi u (a.pos (κ .right (τ .right))) = x ∧ a.pos (κ .right (τ .right)) = c.pos (κ .left (τ .left)) := by
  have hm := G.mz hx
  have hT : ∀ s, τ s ∈ Ioo 0 T' := fun s => ⟨(hx.mem s).1, (hx.mem s).2.trans_le G.TT⟩
  obtain ⟨h1, h2⟩ := G.run .right _ (hT _)
  obtain ⟨h3, h4⟩ := G.run .left _ (hT _)
  rw [hx.run] at h2 h4
  refine ⟨h2.symm, ?_⟩
  have h5 := mm_inj G.hu h1 h3 (OnePoint.coe_injective (h2.symm.trans h4))
  refine h5.trans ?_
  show deck m _ = _
  rw [hm, dk0]

theorem rat_strict (hθ : θ ∈ rationalAngles) : θ ∈ strictAngles := hθ.1

theorem held_pool (hθ : θ ∈ rationalAngles) : held θ ∈ Pool := ⟨⟨by simp [held, HitProgram.letters], fun θ' h' => by
    simp only [held, HitProgram.letters, List.map_nil, Option.toList_some, List.nil_append, List.mem_singleton] at h'; exact h' ▸ hθ⟩, rfl⟩

/-- **The threads near the target** (deterministic). -/
theorem threads_of {D : HitBook} {w : Word} {g : HField} {Tq : Set HField} {Gc : HField → Curve} {x₀ : WPField (sd (dual K)).r} {V : Window} {t₀ : ℝ}
    (hK : 4 < K) (hθ : θ ∈ rationalAngles) (hTq : ∀ f e, f ∈ Tq → shift f e ∈ Tq → e = 0) (hX : (fullLift K w u g).finish = pt 0) (P : Pf K u Tq Gc θ x₀)
    (hA : Agr (sd (dual K)).r (ctr u) t₀ V (centeredOut (dual K) g) x₀.rep) (hV : ∀ ζ : ℂ, ζ.re < b → ctr u + Complex.exp ζ ∈ points V)
    (G : Grm u (geometricBanks K w u g) (fullLift K w u g) (trn n (lo K x₀)) (trn n (up K x₀)) m b T T' κ) (R₀ : ℝ) :
    ∃ R < R₀, (∀ r ≤ R, deck n (md K θ x₀ r) ∈ Om u) ∧ ∃ x ∈ commonInterior (geometricBanks K w u g),
      Threads D K w u (· ∈ Tq) θ g x (crvB u (deck n ∘ md K θ x₀) R) := by
  have M := P.pg.mid.trn P.sht.la P.sht.lc n
  obtain ⟨Q, hQ⟩ := (M.lk.lo.eventually_lt_atBot b).exists_forall_of_atBot
  obtain ⟨B, hB⟩ := low_part M.lk (min Q R₀)
  obtain ⟨x, τ, hx, hτ⟩ := G.early hX B
  obtain ⟨h1, h2⟩ := G.meet hx
  obtain ⟨R, hR⟩ := G.at_con M h2
  have hRl := hB R (by rw [hR]; exact hτ)
  have hb : ∀ r ≤ R, ((deck n ∘ md K θ x₀) r).re < b := fun r hr => hQ r (hr.trans (hRl.le.trans (min_le_left _ _)))
  have hO : ∀ r ≤ R, (deck n ∘ md K θ x₀) r ∈ Om u := fun r hr => G.om _ (hb r hr)
  refine ⟨R, hRl.trans_le (min_le_right _ _), hO, x, G.common hx, crvB_simple G.hu M.lk hO, (crvB_ends G.hu M.lk hO).1,
    (crvB_ends G.hu M.lk hO).2.trans (by rw [hR]; exact h1), fun d hd => ?_⟩
  have h00 : (geometricBanks K w u g .left).run 0 = pt 0 := ((G.occ.1.1.1 .left).2.1).trans hX
  refine G.thr h00 M hx hR hb (Y := fun C => (wayG D K (coverDisk u ∘ (d C).f) (held θ) ((d C).coverField K u g)).map (d C).f) fun C hC => ?_
  obtain ⟨l, e, E, -⟩ := G.erl hx hC
  have hc := hd C hC
  obtain ⟨v1, v2, -, -, v5⟩ := hc.valid
  have hp := held_pool hθ
  exact ⟨(d C).f, v1, cll hK hTq P.pg G E v1 v2 v5 hc.typ hV hA (hc.good.simple _ hp) (hc.good.start _ hp) (hc.good.finish _ hp)
    ((hc.good.chord _ hp).trans hc.good.half)⟩

/-- **`GermStep`**, from the stems of the banks. -/
theorem germStep_of (h66 : N56_9Fin.Used66_3) : GermStep := by
  intro K hK
  obtain ⟨Tq, hTm, hT1, hT2⟩ := exists_typ (N37_3A.harmonic_mean (criticalPair K) K)
  refine ⟨(· ∈ Tq), hT1, fun D w u hD hw hu θ hθ => ?_⟩
  have hθ' := rat_strict hθ
  have hk : flowing (dual K) := N19_1Cor.dual_flow hK.1
  obtain ⟨Gc, hGc, hl⟩ := held_law hK.1 hθ'
  have hTq : ∀ᵐ g ∂(gapHeights (dual K)).law, sgn K g ∈ Tq := by
    have h1 : ∀ᵐ f ∂(gapHeights (dual K)).law.map (sgn K), f ∈ Tq := by rw [law_signed hK]; exact hT1
    exact ae_of_ae_map (N48_4Fin.meas_sgn K).aemeasurable h1
  have hP := plane_ae (u := u) hK hθ' hTq hGc (hl.mono fun g a => ⟨a.1, a.2.1⟩)
  have hg := N64_3Fin.ae_good (θ := θ - π) hk (N47_2Fin.outerSteps_valid K w) (ctr_mem hu)
  filter_upwards [bnk_ae h66 hK hw hu hP, N65_4Fin.out_ae w hg, (h66 K w u hK hw hu).1.2.2] with g a1 a2 a3
  obtain ⟨x₀, V, n, b, T, T', κ, P, hA, hV, G, hgo⟩ := a1
  obtain ⟨-, hX, -, -, -⟩ := a3.1
  have M := P.pg.mid.trn P.sht.la P.sht.lc n
  obtain ⟨R₀, hR₀⟩ := start_of hu a2 hgo M.lk fun r => (N29_5Fin.exp_deck n _).trans (P.emd r)
  obtain ⟨R, hR, hO, x, hx, hT⟩ := threads_of (D := D) hK.1 hθ hT2 hX P hA hV G R₀
  exact ⟨x, hx, _, hT, hR₀ R hR hO⟩

end IGBlueprint.Lib.N69_1Fin
