import IGBlueprint.Lib.N31_1FinMBank
import IGBlueprint.Lib.N31_1FinMEnd
import IGBlueprint.Lib.N27_1Q13
import IGBlueprint.Lib.N27_3FinRule

/-!
# Node 31.1, piece M: a landing in a window at a bank is a trial with gap zero

`bankTrial`: the statement `BankTrial`. The landing point is the bank point `y₀ + a x`, which is outside the bad set, so its
visit `s` is isolated. The side, the integer and the gap are read in the small bank chart at this point at the time `q`
(`bank_now`), the past of the helper ray is read in the whole window (`window_end`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Sees Lands LogArc Bk Loc Times ph Ar hdk exists_times bk_sub exp_new exp_old up_half
  half_hdk real_hdk Reads)
open IGBlueprint.Lib.N28_2Fin (Fine)
open IGBlueprint.Lib.N27_1Q13 (T_nhds bank_turn)

/-- **A landing in a window at a bank is a trial with gap zero.** -/
theorem bankTrial : BankTrial := by
  intro k θ hk d U z z' γ γ' g e q hR he hγ' hg y₀ a ha ha1 hbk N hN O hO hOU hφO hland hsee
  have hγ := hR.fine
  have hq := hR.live
  have hel : LogArc univ e.tipLog :=
    ⟨isOpen_univ, fun _ _ => subset_univ _, he.cont.continuousOn, he.line.inj.injOn, he.line.lo⟩
  have hal : LogArc (N25_6Fin.Alive (around U z) γ) (deck 0 ∘ Ray.logPath (around U z) γ) := hγ.logArc 0
  have hbl := hγ'.logArc 0
  have hqa : q ∈ N25_6Fin.Alive (around U z) γ := hq
  have hread : ∀ t ≤ q, (deck 0 ∘ Ray.logPath (around U z) γ) t = e.tipLog t := fun t ht => by
    show deck 0 (Ray.logPath (around U z) γ t) = _
    rw [N27_1Q13.deck_zero, hR.log t ht]
  obtain ⟨hz', x, hxN, hx2, τ, hτ, hτp, hbef, hlate⟩ := window_end (θ := θ) hk hγ' hg he ha ha1 hbk hO hOU hφO hland hsee
  set A := Passage.ray U z γ k θ with hA
  set b := Passage.ray U z' γ' k θ with hb
  -- the bank point and its visit
  set c : ℝ := a * x with hc
  have hcR : c ∈ Ioo (-(2 * a)) (2 * a) := by
    have h1 := abs_lt.1 hx2
    constructor <;> nlinarith [h1.1, h1.2]
  have hy := hbk c hcR
  obtain ⟨s, hsq, hes, hiso⟩ := hN (y₀ + c) ⟨hy, hxN⟩
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_times he q
  have hT : Times e q T := ⟨hT1, hT2, hT3⟩
  obtain ⟨hvis, hPsi, hTq⟩ := hT.val _ (bk_sub hy)
  have hTs : T (y₀ + c) = s := by
    by_contra hne
    have h1 : e.η (T (y₀ + c)) = e.η s := by rw [hes, hPsi, he.exp]
    exact hiso {T (y₀ + c)}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
      (h1 ▸ subset_closure ⟨T (y₀ + c), ⟨hTq, fun h => h rfl⟩, rfl⟩)
  have hφc : ph e q y₀ (c : ℂ) = e.η s := by
    rw [hes]; unfold ph; rw [← Complex.ofReal_add]
  have hold : e.η s ∈ e.trace q := Or.inr ⟨s, hsq.le, rfl⟩
  have hsa : s ∈ A.I := hal.low q hqa hsq.le
  have hap : ∀ t ≤ q, A.pos t = e.η t + z := fun t ht => hR.pos he ht
  have haI : A.I ∩ Iic q = Iic q := inter_eq_right.2 (hal.low q hqa)
  have hla : A.localArc s := hγ.isPath.arc _ hsa
  have hlb : b.localArc τ := hγ'.isPath.arc _ hτ
  have heq : A.pos s = b.pos τ := by rw [hap _ hsq.le, hτp, hφc]
  have hisoA : A.isolatedIn (A.I ∩ Iic q) s := by
    refine ⟨hla, by rw [haI]; exact hsq.le, fun M hM hcl => hiso M hM ?_⟩
    rw [haI] at hcl
    have h1 : A.pos '' (Iic q \ M) = (fun w => w + z) '' (e.η '' (Iic q \ M)) := by
      rw [image_image]
      exact image_congr fun t ht => hap t ht.1
    rw [h1, hap _ hsq.le] at hcl
    have h2 := map_mem_closure (continuous_sub_right z) hcl (t := e.η '' (Iic q \ M)) (by
      rintro _ ⟨w, hw, rfl⟩
      simpa using hw)
    simpa using h2
  -- the straightening and the bank chart at the visit
  obtain ⟨f, hf⟩ := N27_3Fin.exists_straight hla
  obtain ⟨δ, ε, hS⟩ := hR.str he hsq hisoA hf
  obtain ⟨r, hL, hB⟩ := bank_now he hS hT hy hTs
  have h0r : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [hL.rpos], hL.rpos⟩
  obtain ⟨m, hm1, hm2⟩ := bank_turn hf.1 hB h0r
  have hφ0 : ph e q (y₀ + c) ((0 : ℝ) : ℂ) = e.η s := by
    rw [ph_move, Complex.ofReal_zero, add_zero, hφc]
  simp only [add_zero, hTs] at hm1
  -- the helper ray before the landing is off the past of the receiver
  have hnew : ∀ u ∈ halfDisk (2 * a), ph e q y₀ u ∉ e.trace q := fun u hu => exp_new he (up_half hu)
  have hoff : ∀ v < τ, b.pos v ≠ z ∧ ∀ t ≤ q, b.pos v ≠ A.pos t := fun v hv => by
    obtain ⟨u, hu, h1⟩ := hbef v hv
    refine ⟨fun h => Complex.exp_ne_zero _ (show ph e q y₀ u = 0 by rw [h1] at h; simpa using h), fun t ht h =>
      hnew u hu (Or.inr ⟨t, ht, ?_⟩)⟩
    rw [h1, hap t ht] at h
    exact (add_right_cancel h).symm
  have hearl : ∀ v ∈ b.I, b.earlier v ⊆ insert z' (b.pos '' Iic v) := fun v hv => hγ'.earlier_subset hv
  have hIm : (a : ℂ) * Complex.I ∈ halfDisk (2 * a) := seat_in ha
    ⟨show 0 < Complex.I.im by simp, by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num⟩
  refine ⟨s, τ, ⟨hq, hsq, hisoA, ⟨hlb, ⟨hτ, mem_Iic.2 le_rfl⟩, ?_⟩, heq, ?_⟩, ?_, ⟨⟨hla, hlb, heq⟩, ?_⟩, ?_⟩
  · -- the arrival is fresh
    intro M hM hcl
    obtain ⟨l, hl, hlM⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := τ)).1 (mem_nhdsWithin_of_mem_nhds hM)
    have hlτ : l < τ := hl
    have hsub : (b.I ∩ Iic τ) \ M ⊆ b.I ∩ Iic l := by
      refine fun t ht => ⟨ht.1.1, ?_⟩
      by_contra h2
      rcases (mem_Iic.1 ht.1.2).eq_or_lt with h3 | h3
      · exact ht.2 (h3 ▸ mem_of_mem_nhds hM)
      · exact ht.2 (hlM ⟨not_le.1 h2, h3⟩)
    have h1 : b.pos τ ∈ b.earlier l := closure_mono (image_mono hsub) hcl
    rcases hearl l (hbl.low τ hτ hlτ.le) h1 with h2 | ⟨v, hv, h2⟩
    · rw [hτp, hz'] at h2
      exact hnew _ hIm (by rw [← add_right_cancel h2, hφc]; exact hold)
    · obtain ⟨u, hu, h3⟩ := hbef v (lt_of_le_of_lt hv hlτ)
      rw [h3, hτp] at h2
      exact hnew u hu (by rw [add_right_cancel h2, hφc]; exact hold)
  · rw [haI, Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨t, ht, h1⟩
    exact (hoff v hv.2).2 t ht h1.symm
  · -- the past of the helper ray
    refine (hearl τ hτ).trans ?_
    rintro _ (rfl | ⟨v, hv, rfl⟩)
    · rw [hz']
      exact hφO _ (half_hdk hIm)
    · rcases (mem_Iic.1 hv).eq_or_lt with rfl | h1
      · rw [hτp]; exact hφO _ (real_hdk hcR)
      · obtain ⟨u, hu, h2⟩ := hbef v h1
        rw [h2]; exact hφO u (half_hdk hu)
  · -- the gap
    have hF0 : f.F (e.η s + z) = 0 := by rw [← hap _ hsq.le]; exact hf.2.1
    refine ⟨f, hf, ?_, m, m, ⟨?_, ?_⟩, ?_⟩
    · have hside : ∀ᶠ v in 𝓝[<] τ, 0 < f.height d b v := by
        filter_upwards [hlate r T hL] with v hv
        obtain ⟨u, hu, h1, -⟩ := hv
        have h2 : d.sign * (f.F (ph e q (y₀ + c) u + z)).im < 0 := hB.side u hu
        show 0 < -d.sign * (f.F (b.pos v)).im
        rw [h1]; linarith
      exact ⟨hside.mono fun _ h => h.le, hside.frequently⟩
    · filter_upwards [hm1, Ioo_mem_nhdsGT hsq] with u hu huq
      show logSecants (N25_6Fin.Alive (around U z) γ) (deck 0 ∘ Ray.logPath (around U z) γ) s u +
        expTurn ((deck 0 ∘ Ray.logPath (around U z) γ) s) ((deck 0 ∘ Ray.logPath (around U z) γ) u) +
          f.L (A.pos s) (A.pos u) = _
      rw [N27_3K8.secants_eq hal hel hqa (mem_univ q) hread huq.1 huq.2.le, hread _ hsq.le, hread _ huq.2.le,
        hap _ hsq.le, hap _ huq.2.le]
      exact hu
    · filter_upwards [hlate r T hL] with v hv
      obtain ⟨u, hu, h1, h2⟩ := hv
      have h3 := hm2 u hu
      rw [hφ0, hF0, sub_zero] at h3
      show b.arg v τ + f.L (b.pos v) (b.pos τ) = Flattening.halfArg d (-(f.F (b.pos v))) + fullTurn * m
      rw [h2, h1, hτp, hφc, ← h3]
      ring
    · show (0 : ℝ) = b.offset - A.offset + ((m - m : ℤ) : ℝ) * period k
      rw [show b.offset = A.offset from rfl]; simp
  · filter_upwards [self_mem_nhdsWithin] with v hv h1
    rcases hγ.earlier_subset hqa h1 with h2 | ⟨t, ht, h2⟩
    · exact (hoff v hv).1 h2
    · exact (hoff v hv).2 t ht h2.symm

end IGBlueprint.Lib.N31_1Fin
