import IGBlueprint.Lib.N69_2FinPcs
import IGBlueprint.Lib.N65_4FinGo
import IGBlueprint.Lib.N59_1FinPar
import IGBlueprint.Lib.N65_4FinEnd
import IGBlueprint.Lib.N68_1FinMai

/-!
# Node 69.2, `BankStep`: the split

`Mt K w u g i Ψ s`: the walk `s` of the copy `i`, taken to the cover. The two steps:
* `StartStep`: the bank passes through the source of the copy, and then it starts as the walk of the copy;
* `GoStep`: at a common point with a common past the bank and the walk go on together.

**`bankStep_of_steps`**: `BankStep` from the two steps. `cht_far`: the chart of a copy takes no value `pole`, except at the closing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Meet Ahead)
open IGBlueprint.Lib.N65_4Fin (joined joined_bank out_joined go_far)

variable {K : ℝ} {w : Word} {a : Arrival} {i : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ} {g : HField} {s : Side}

/-- The walk of the copy in the cover. -/
def mtV (K : ℝ) (a : Arrival) (i : ℕ) (Ψ : SphereMap) (s : Side) : Curve := (wlkV K a i s).map (outF a i Ψ)

/-- **The start of a copy**: the bank passes through the source and starts there as the walk of the copy. -/
def StartAt (K : ℝ) (a : Arrival) (i : ℕ) (Ψ : SphereMap) (Z : BankPair) (s : Side) : Prop :=
  ∃ T ∈ Ico (0 : ℝ) 1, (Z s).run T = chtV a i Ψ pole ∧ ((Z s).part T 1).initialAgreement (mtV K a i Ψ s)

/-- The clauses under which the two steps are stated. -/
def Every (Q : (K : ℝ) → (u : ℂ) → HField → Arrival → ℝ → SphereMap → BankPair → ℕ → Side → Prop) : Prop :=
  ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ∀ l Ψ, StemGood u (low K w u g) (stm K w u g) l →
      Unfold u (low K w u g) (stm K w u g) l Ψ → ∀ i ≤ (low K w u g).index.natAbs, ∀ s,
        Q K u g (low K w u g) l Ψ (geometricBanks K w u g) i s

/-- **The starts**, given the banks in the copies before. -/
def StartStep : Prop := Every fun K _ _ a _ Ψ Z i s => (∀ j < i, BankAt K a j Ψ Z) → StartAt K a i Ψ Z s

/-- **The bank and the walk of the copy go on together.** -/
def GoStep : Prop := Every fun K _ _ a _ Ψ Z i s => ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
  Meet (Z s) (mtV K a i Ψ s) t v → Ahead (Z s) (mtV K a i Ψ s) t v

/-! ### The pole is not on a copy -/

/-- An integer lap on the boundary of the first region is the pole of the slit. -/
theorem lap_only (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (m : ℤ) {y : Sph} (hy : y ∈ closure half) (h : Ψ y = lapAt m) : m = a.index ∧ y = pole := by
  have hfr : lapAt (m : ℝ) ∉ half := fun h1 => by
    have := N65_3Fin.lapAt_front (m : ℝ)
    rw [N17_2Far.isOpen_half.frontier_eq] at this; exact this.2 h1
  have hm := hS.slit.mid
  have hlap := hS.lap
  have hne : ∀ n : ℤ, l ≠ n := fun n e => by
    rw [e] at hlap
    have h1 : (0 : ℝ) < ((n - a.index + 1 : ℤ) : ℝ) := by push_cast; exact hlap.1
    have h2 : ((n - a.index + 1 : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; exact hlap.2
    have h1' : 0 < n - a.index + 1 := by exact_mod_cast h1
    have h2' : n - a.index + 1 < 1 := by exact_mod_cast h2
    omega
  have hinj : ∀ {x y : ℝ}, lapAt x = lapAt y → x = y := fun {x y} e => by have := congrArg lapOf e; rwa [lapOf_lap, lapOf_lap] at this
  have h0 : ∀ x : ℝ, lapAt x ≠ pt 0 := fun x e => by
    have h1 := congrArg exchange e
    rw [N17_2Ends.exchange_pt_zero] at h1
    have h2 : exchange (lapAt x) = realPt (fullTurn * x) := N3_2.exchange_exchange _
    rw [h2] at h1; exact OnePoint.coe_ne_infty _ h1
  -- a point of the stem on the boundary
  have hstem : ∀ {n : ℤ}, lapAt (n : ℝ) ∈ S.trace → False := fun {n} h1 => by
    obtain ⟨r, hr, e⟩ := h1
    rcases hr.1.eq_or_lt with h2 | h2
    · rw [← h2] at e; exact h0 _ (e.symm.trans hS.start)
    rcases hr.2.eq_or_lt with h3 | h3
    · rw [h3] at e; exact hne n (hinj (hS.finish.symm.trans e))
    · have h4 := hS.inner ⟨r, ⟨h2, h3⟩, e⟩
      have := N65_3Fin.lapAt_front (n : ℝ)
      rw [N17_2Far.isOpen_half.frontier_eq] at this; exact this.2 h4
  have hy' : y ∈ frontier half := by
    rw [N17_2Far.isOpen_half.frontier_eq]
    exact ⟨hy, fun h1 => hfr (h ▸ hU.sub (mem_image_of_mem _ h1))⟩
  have hb : ∀ {X : Curve} {x e : Sph}, X.Simple → x ∈ X.trace → e = X.finish → (X.between x e).trace ⊆ X.trace := fun {X x e} hX hx he => by
    show (X.part (X.firstTime {x}) (X.firstTime {e})).trace ⊆ _
    rw [show X.firstTime {e} = 1 from by rw [he]; exact N15_1.firstTime_run hX ⟨zero_le_one, le_rfl⟩]
    have h1 := N4_1.firstTime_mem X {x}
    exact N67_1Fin.part_sub h1.1 h1.2 le_rfl
  rw [front_split hm] at hy'
  rcases hy' with (h1 | h1) | h1
  · have h2 := mem_image_of_mem Ψ h1
    rw [← line_img hU, hU.right, h] at h2
    exact (hstem (hb hS.simple hU.common.1 hS.finish.symm h2)).elim
  · have h2 := mem_image_of_mem Ψ h1
    rw [← line_img hU, hU.left, h] at h2
    have h3 : (S.map (coverShift 1)).finish = lapAt (l+1) := by
      rw [(N59_2Fin.map_facts' (N4_1.isCompact_trace S) subset_rfl (N59_2Fin.continuous_coverShift 1).continuousOn).2.1, hS.finish, shift_lap]; push_cast; rfl
    have h4 : (S.map (coverShift 1)).Simple := N67_1Fin.simple_map hS.simple (N59_2Fin.continuous_coverShift 1) (mob_shift 1).bij.1
    have h5 := hb h4 hU.common.2 h3.symm h2
    rw [N59_2Fin.map_shift_trace] at h5
    obtain ⟨p, hp, e⟩ := h5
    have h6 : p = lapAt ((m - 1 : ℤ) : ℝ) := (mob_shift 1).bij.1 (by rw [e, shift_lap]; congr 1; push_cast; ring)
    exact (hstem (h6 ▸ hp)).elim
  · have h2 := mem_image_of_mem Ψ h1
    rw [hU.free, h] at h2
    obtain ⟨t, ht, e⟩ := h2
    have e1 := hinj e
    rw [e1] at ht
    have h3 : (((m - a.index : ℤ) : ℝ)) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hlap.2, hlap.1, ht.1]
    have h4 : ((-1 : ℤ) : ℝ) < ((m - a.index : ℤ) : ℝ) := by push_cast; linarith [ht.2, hlap.2, hlap.1, ht.1]
    have h3' : m - a.index < 1 := by exact_mod_cast h3
    have h4' : -1 < m - a.index := by exact_mod_cast h4
    have h5 : m = a.index := by omega
    exact ⟨h5, hU.inj hy (frontier_subset_closure N17_2Far.pole_mem_frontier) (by rw [h, hU.pole, h5])⟩

/-- **The chart of a copy is the pole only at the closing** (of the last copy). -/
theorem cht_far (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hi : i ≤ a.index.natAbs) {x : Sph} (hx : x ∈ closure half)
    (h : outF a i Ψ x = pole) : x = pole := by
  have hg := gap_ne (i := i) hS.slit.mid
  have h1 : coverShift (shfV a i) (Ψ (Rm a i x)) = pole := by
    have : outF a i Ψ x = coverShift (shfV a i) (Ψ (Rm a i (exchange (exchange x)))) := rfl
    rw [N3_2.exchange_exchange] at this; rw [← this]; exact h
  have h2 : Ψ (Rm a i x) = lapAt ((-shfV a i : ℤ) : ℝ) := (mob_shift (shfV a i)).bij.1 (by rw [h1, shift_lap, ← lap_zero]; congr 1; push_cast; ring)
  obtain ⟨h3, h4⟩ := lap_only hS hU _ ((Rm_mob hg).closed hx) h2
  have h5 : i = a.index.natAbs := by
    unfold shfV at h3
    split_ifs at h3 with h6 <;> omega
  subst h5
  exact (Rm_mob hg).bij.1 (h4.trans Rm_last.symm)

/-! ### The assembly -/

theorem mt_facts (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (h : N47_2Fin.Wal.Tri (wlkV K a i .left) (wlkV K a i .right) (chdV a i K)) (s : Side) :
    (mtV K a i Ψ s).Simple ∧ (mtV K a i Ψ s).start = chtV a i Ψ pole ∧ (mtV K a i Ψ s).finish = chtV a i Ψ (pt 0) ∧
      (mtV K a i Ψ s).trace = outF a i Ψ '' (wlkV K a i s).trace ∧ (wlkV K a i s).trace ⊆ closure half ∧ (wlkV K a i s).Simple := by
  have hF := outF_strip (gap_ne (i := i) hS.slit.mid) hU
  have h1 : (wlkV K a i s).Simple := by cases s; exacts [h.sL, h.sR]
  have h2 : halfChord (wlkV K a i s) := by cases s; exacts [h.hL, h.hR]
  obtain ⟨e1, e2, e3⟩ := N59_2Fin.map_facts' (N4_1.isCompact_trace (wlkV K a i s)) subset_rfl (hF.1.1.2.mono h2.2.2)
  refine ⟨N7_4Fin.simple_map' h1 (hF.1.1.2.mono h2.2.2) (hF.2.mono h2.2.2), e1.trans ?_, e2.trans ?_, e3, h2.2.2, h1⟩
  · rw [h2.1]; exact congrArg (chtV a i Ψ) N17_2Ends.exchange_pt_zero
  · rw [h2.2.1]; exact congrArg (chtV a i Ψ) N17_2Ends.exchange_pole

/-- **One bank in one copy.** -/
theorem bank_one {Z Y : Curve} (hZ : Z.Simple) (hY : Y.Simple) (hf : Z.finish = pole) (hp : ∀ r ∈ Icc (0 : ℝ) 1, Y.run r = pole → r = 1)
    {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) (h1 : Z.run T = Y.start) (h2 : (Z.part T 1).initialAgreement Y)
    (hgo : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, Meet Z Y t v → Ahead Z Y t v) :
    Z.precedes Y.start Y.finish ∧ Y = Z.between Y.start Y.finish := by
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1, hT.2.le⟩
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨φ, hφ⟩ := N59_1Fin.part_param hZ hT.1 hT.2 le_rfl
  have hle : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y → φ x ≤ φ y := fun hx hy h => hφ.mono.monotoneOn hx hy h
  have hcl : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → φ r ∈ Icc (0 : ℝ) 1 := fun {r} h =>
    ⟨hT.1.trans (hφ.zero ▸ hle I0 h h.1), hφ.one ▸ hle h I1 h.2⟩
  obtain ⟨A, hA, ⟨t₀, ht₀, e1⟩, ⟨v₀, hv₀, e2⟩⟩ := h2
  have hs : (Z.part T 1).Simple := fun x hx y hy e => by
    rw [← hφ.run x hx, ← hφ.run y hy] at e
    exact hφ.mono.injOn hx hy (hZ (hcl hx) (hcl hy) e)
  have hpart : ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ 1 → (Z.part T 1).part x y = Z.part (φ x) (φ y) := fun hx hxy hy =>
    hφ.part hZ hs hT.1 le_rfl hx hxy hy
  have hne : (Z.part T 1).run t₀ ≠ (Z.part T 1).run 0 := fun e => by
    have h3 := hs ht₀ ⟨le_rfl, zero_le_one⟩ e
    rw [h3] at e1
    obtain ⟨x, hx, y, hy, hxy⟩ := hA
    rw [← e1, N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton] at hx hy
    exact hxy (hx.trans hy.symm)
  obtain ⟨t, ht, v, hv, -, h3, h4⟩ := go_far (P := fun _ => True) ht₀ hv₀ (e1.trans e2.symm) hne fun t ht v hv _ e _ => by
    have hφt := hφ.mono I0 ⟨ht.1.le, ht.2.le⟩ ht.1
    rw [hφ.zero] at hφt
    have hφt' := hφ.mono ⟨ht.1.le, ht.2.le⟩ I1 ht.2
    rw [hφ.one] at hφt'
    have hm : Meet Z Y (φ t) v := ⟨T, ⟨hT.1, hφt⟩, 0, ⟨le_rfl, hv.1⟩, by rw [← e, hpart le_rfl ht.1 ht.2.le, hφ.zero]⟩
    obtain ⟨p, hp, q, hq, e3⟩ := hgo _ ⟨hT.1.trans_lt hφt, hφt'⟩ v hv hm
    obtain ⟨p', hp', e4⟩ := hφ.surj ⟨hφt.le.trans hp.1.le, hp.2⟩
    have ha : t < p' := by
      by_contra h
      have := hle hp' ⟨ht.1.le, ht.2.le⟩ (not_lt.1 h)
      rw [e4] at this; exact absurd hp.1 (not_lt.2 this)
    exact ⟨p', ⟨ha, hp'.2⟩, q, hq, by rw [hpart ht.1.le ha hp'.2, e4, e3]⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hrun : (Z.part T 1).run t = Y.run v := by
    have := congrArg (fun c : Curve => c.run 1) h3
    simpa only [N67_1Fin.run_p1] using this
  have hv1 : v = 1 := by
    rcases h4 with h4 | h4 | h4
    · rw [h4, N67_1Fin.run_p1] at hrun
      exact hp v ⟨hv.1.le, hv.2⟩ (hrun.symm.trans hf)
    · exact h4
    · exact absurd trivial h4
  subst hv1
  have e4 : Z.part T (φ t) = Y := by
    have := hpart le_rfl ht.1 ht.2
    rw [hφ.zero] at this
    rw [← this, h3]; exact StrongMarkov.part_zero_one' Y
  have e5 : Z.run (φ t) = Y.finish := by rw [hφ.run t htI]; exact hrun
  have f1 : Z.firstTime {Y.start} = T := by rw [← h1]; exact N15_1.firstTime_run hZ hTI
  have f2 : Z.firstTime {Y.finish} = φ t := by rw [← e5]; exact N15_1.firstTime_run hZ (hcl htI)
  refine ⟨⟨h1 ▸ mem_image_of_mem _ hTI, e5 ▸ mem_image_of_mem _ (hcl htI), ?_⟩, ?_⟩
  · rw [f1, f2, ← hφ.zero]; exact hle I0 htI ht.1.le
  · show Y = Z.part (Z.firstTime {Y.start}) (Z.firstTime {Y.finish})
    rw [f1, f2, e4]

/-- **`BankStep` from its two steps.** -/
theorem bankStep_of_steps (I : N68_1Fin.Inps) (hA : StartStep) (hG : GoStep) : BankStep := by
  intro K w u hK hw hu
  filter_upwards [hA K w u hK hw hu, hG K w u hK hw hu, ownStep hK hw hu, I.inp.banks_ae hK hw hu, I.inp.fact_ae hK hw hu,
    N65_4Fin.rooted_ae I.inp K w u hK hw hu] with g g1 g2 g3 g4 g5 g6 hl l Ψ hS hU i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi s
    obtain ⟨m1, m2, m3, -, m5, m6⟩ := mt_facts hS hU (own_tri rfl (g3 hS.hit i hi)) s
    obtain ⟨T, hT, h1, h2⟩ := g1 hl l Ψ hS hU i hi s fun j hj => ih j hj (hj.le.trans hi)
    obtain ⟨b1, -, b3, -⟩ := joined_bank (d := fusedAt K w g u) hu g5.1.glue g6 s
    have hZ : geometricBanks K w u g s = joined (fusedAt K w g u) s := congrFun g4.2 s
    rw [← hZ] at b1 b3
    have hF := outF_strip (gap_ne (i := i) hS.slit.mid) hU
    have h3 := bank_one b1 m1 b3 (fun r hr e => ?_) hT (h1.trans m2.symm) h2 (g2 hl l Ψ hS hU i hi s)
    · rw [m2, m3] at h3; exact h3
    · -- the walk is at the pole only at its end
      have hd := (wlkV K (low K w u g) i s)
      have e1 : (mtV K (low K w u g) i Ψ s).run r ∈ outF (low K w u g) i Ψ '' (wlkV K (low K w u g) i s).trace := by
        rw [← (mt_facts hS hU (own_tri rfl (g3 hS.hit i hi)) s).2.2.2.1]; exact mem_image_of_mem _ hr
      obtain ⟨x, hx, e2⟩ := e1
      have e3 := cht_far hS hU hi (m5 hx) (e2.trans e)
      refine m1 hr ⟨zero_le_one, le_rfl⟩ ?_
      show _ = (mtV K (low K w u g) i Ψ s).finish
      rw [m3, ← e2, e3]; exact congrArg (chtV _ i Ψ) N17_2Ends.exchange_pole

end IGBlueprint.Lib.N69_2Fin
