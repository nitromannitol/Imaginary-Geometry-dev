import IGBlueprint.Lib.N60_4FinBan
import IGBlueprint.Lib.N47_4FinEsc
import IGBlueprint.Lib.N57_2FinUnq

/-!
# Node 72.2, `FreshStep`: the limit band with chosen cuts

`limit`: a path in the disc with a fresh end and with bands at a dense set of cuts, each with a property `P`, has a band. A disk of this band
which does not touch the end is a disk of a cut with `P`; there the path has the same piece in it and the walks have the same tails.
The band is the one of 60.4 (`N60_4Fin.Lim`), for all `K > 4`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N60_4Fin
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 fill_mono isClosed_fill subset_fill ordered_of compl_fill first_run)

local notation "I" => unitInterval

variable {X c : Curve} {Z : BankPair} {W : ℕ → BankPair} {σ : ℕ → ℝ} {K t : ℝ} {C : Chamber}

theorem part_cut (c : Curve) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (c.part 0 σ).part a b = c.part (σ * a) (σ * b) := by
  refine N1_2.ofFun_congr fun s hs => ?_
  have h1 : a + (b - a) * s ∈ Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [mul_nonneg hs.1 hb.1, mul_nonneg (sub_nonneg.2 hs.2) ha.1]
    · nlinarith [mul_le_mul_of_nonneg_left hb.2 hs.1, mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.2 hs.2)]
  rw [N17_1Fin.part_run c hσ h1]
  congr 1; ring

/-- `N60_4Fin.exists_lim` with cuts of a chosen kind. -/
theorem exists_lim' (hX : Fresh K X) (P : ℝ → BankPair → Prop)
    (hP : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ σ ∈ Ioo a b, ∃ W : BankPair, W.bandLaw K (X.part 0 σ) ∧ P σ W) :
    ∃ Z σ W, Lim K X Z σ W ∧ ∀ n, P (σ n) (W n) := by
  choose Z h1 h2 h3 h4 h5 h6 using walk_limit hX
  have hu : ∀ n : ℕ, (1 : ℝ) - 1 / (n + 1) < 1 - 1 / ((n + 1 : ℕ) + 1) := fun n => by
    have : (1 : ℝ) / ((n + 1 : ℕ) + 1) < 1 / (n + 1) := one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    linarith
  have hu0 : ∀ n : ℕ, (0 : ℝ) ≤ 1 - 1 / (n + 1) := fun n => by
    have : (1 : ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    linarith
  have hu1 : ∀ n : ℕ, (1 : ℝ) - 1 / (n + 1) < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose σ hσ W hW hPW using fun n : ℕ => hP _ _ (hu0 n) (hu n) (hu1 _).le
  have hlt : ∀ n, σ n < 1 := fun n => (hσ n).2.trans (hu1 _)
  have hev : ∀ t < (1 : ℝ), ∀ᶠ n in atTop, t < σ n := fun t ht => by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 - t by linarith))] with n hn
    linarith [(hσ n).1]
  refine ⟨Z, σ, W, ⟨hX, fun s => ⟨h1 s, h2 s, h3 s⟩, h4, fun n => (hu0 n).trans_lt (hσ n).1, hlt,
    monotone_nat_of_le_succ fun n => ((hσ n).2.trans (hσ (n + 1)).1).le, hW, fun t ht => ?_, fun B hB => ?_⟩, hPW⟩
  · have key : ∀ s, ∀ᶠ n in atTop, ∀ z ∈ X.trace, ft X z ≤ t → (z ∈ (W n s).trace ↔ z ∈ (Z s).trace) := fun s => by
      have hcl : IsClosed (X.run '' Icc 0 t) := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
      have h0 : (Z s).run 0 ∈ (X.run '' Icc 0 t)ᶜ := by
        rintro ⟨r, hr, e⟩; exact hX.ne hr.1 (hr.2.trans_lt ht) (e.trans (h2 s))
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hcl.isOpen_compl.preimage (N17_2Window.continuous_run (Z s))) 0 h0
      obtain ⟨σ₁, k1, k2⟩ := h5 s (min (ε / 2) (1 / 2)) ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
      obtain ⟨σ₂, k3, k4⟩ := h6 s t ht
      filter_upwards [hev _ k1.2, hev _ k3.2] with n hn hn' z hz hzt
      refine ⟨fun h => k4 _ ⟨hn', hlt n⟩ _ (hW n) z h hzt, ?_⟩
      rintro ⟨r, hr, rfl⟩
      refine k2 _ ⟨hn, hlt n⟩ _ (hW n) r ⟨?_, hr.2⟩
      by_contra h
      refine hb (show r ∈ ball (0 : ℝ) ε from ?_) ((in_run hz).1 hzt)
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [(not_le.1 h).trans_le (min_le_left (ε / 2) (1 / 2))]
    filter_upwards [hev t ht, key .left, key .right] with n h k1 k2
    exact ⟨h, fun s => by cases s; exacts [k1, k2]⟩
  · obtain ⟨σ₀, k1, k2⟩ := exists_late hX hB
    filter_upwards [hev _ k1.2] with n hn using k2 _ ⟨hn, hlt n⟩ ⟨W n, hW n⟩

/-- **The band of the limit**, for all `K`. -/
theorem band_of_lim (L : Lim K X Z σ W) : Z.bandLaw K X := by
  have he := L.closed_fill
  have hc : IsClosed Z.closed := he ▸ isClosed_fill (N9_8.isClosed_trace X)
  have hn : IsConnected Z.closedᶜ := by
    rw [he, compl_fill]
    exact isConnected_connectedComponentIn_iff.2 L.pole_off
  refine ⟨ordered_of L.pre hc hn, he, ?_, fun h8 => ?_⟩
  · rw [he, disk_one, ← fill_disk 0 zero_le_one, ← disk_one]
    exact fill_mono (L.fresh.sub.trans (insert_subset L.fresh.start_cl subset_closure))
  · refine Subset.antisymm (he ▸ subset_fill _) fun y hy => ?_
    by_cases hyp : y = X.finish
    · exact hyp ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    obtain ⟨σ₀, h1, -, h2⟩ := fillStep K X L.fresh {y}ᶜ isOpen_compl_singleton fun h => hyp h.symm
    obtain ⟨ρ, hρ, V, hV⟩ := L.fresh.dense σ₀ 1 h1.1 h1.2 le_rfl
    have h3 := h2 ρ hρ ⟨V, hV⟩ 1 ⟨hρ.2.le, le_rfl⟩
    rw [StrongMarkov.part_zero_one'] at h3
    have h4 := h3 ⟨he ▸ hy, fun h => h rfl⟩
    rw [← hV.2.1, ← hV.2.2.2 h8, cut_trace X ⟨h1.1.trans hρ.1.le, hρ.2.le⟩] at h4
    obtain ⟨r, hr, e⟩ := h4
    exact ⟨r, ⟨hr.1, hr.2.trans hρ.2.le⟩, e⟩

/-- Two curves with a common last part, which begins at `x`. -/
def TailAt (a b : Curve) (x : Sph) : Prop := ∃ T ψ φ, Rides T a ψ ∧ Rides T b φ ∧ T.start = x

theorem first_of {d : Curve} (hd : d.Simple) {r : ℝ} (hr : r ∈ I) : d.firstTime {d.run r} = r :=
  le_antisymm (N4_1.firstTime_le hr rfl) (le_of_eq (hd (N4_1.firstTime_mem d _) hr (first_run (run_mem d hr))).symm)

theorem prec_run {d : Curve} (hd : d.Simple) {r q : ℝ} (hr : r ∈ I) (hq : q ∈ I) (h : r ≤ q) : d.precedes (d.run r) (d.run q) :=
  ⟨run_mem d hr, run_mem d hq, by rw [first_of hd hr, first_of hd hq]; exact h⟩

/-- **The walks have a common tail from an early point on.** -/
theorem tail_at (L : Lim K X Z σ W) {n : ℕ} {s : Side} {x : Sph} (hx : x ∈ (Z s).trace) (hs : x ≠ X.start)
    (h : ∀ z ∈ X.trace, ft X z ≤ ft X x → (z ∈ (W n s).trace ↔ z ∈ (Z s).trace)) : TailAt (Z s) (W n s) x := by
  have hZ := (L.walk s).1
  have hθ := N4_1.firstTime_mem (Z s) {x}
  have hθ1 : (Z s).firstTime {x} < 1 := hθ.2.lt_of_ne fun e => hs (by
    have := first_run hx
    rw [e] at this
    exact this.symm.trans (L.walk s).2.2)
  obtain ⟨ψ, hψ, h0⟩ := rides_part hZ ⟨hθ.1, hθ1⟩
  set T := (Z s).part ((Z s).firstTime {x}) 1
  have hT : T.Simple := hψ.simple hZ
  have hsub : ∀ {z}, z ∈ T.trace → z ∈ (W n s).trace := fun {z} hz => by
    have h1 := hψ.sub hz
    refine (h z ((L.back s).1 h1) ?_).2 h1
    rw [← L.bk.prec hx h1]
    rw [hψ.trace] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    rw [h0] at hr
    have := prec_run hZ hθ ⟨hθ.1.trans hr.1, hr.2⟩ hr.1
    rwa [first_run hx] at this
  obtain ⟨φ, hφ⟩ := Rides.mk' hT (L.bkn n |>.simple s) (fun z => hsub) (fun u hu v hv huv => by
    rw [(L.bkn n).prec (hsub (run_mem T hu)) (hsub (run_mem T hv)), ← L.bk.prec (hψ.sub (run_mem T hu)) (hψ.sub (run_mem T hv)),
      ← hψ.prec hZ (run_mem T hu) (run_mem T hv)]
    exact prec_run hT hu hv huv) (hψ.finish.trans ((L.walk s).2.2.trans (walk_finish (L.mem n) (L.band n) s).symm))
  refine ⟨T, ψ, φ, hψ, hφ, ?_⟩
  have := hψ.run 0 mem0
  rw [h0, first_run hx] at this
  exact this.symm

/-- **The limit band and the disks away from the end.** -/
theorem limit (hX : Fresh K X) (P : ℝ → BankPair → Prop)
    (hP : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ σ ∈ Ioo a b, ∃ W : BankPair, W.bandLaw K (X.part 0 σ) ∧ P σ W) :
    ∃ Z : BankPair, Z.bandLaw K X ∧
      (∀ C ∈ Z.disks, X.finish ∉ closure C.U → ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ V : BankPair, V.bandLaw K (X.part 0 ρ) ∧ P ρ V ∧ C ∈ V.disks ∧
        C.piece (X.part 0 ρ) = C.piece X ∧ ∀ s, TailAt (Z s) (V s) C.leave) ∧
      ∀ B : Set Sph, X.finish ∈ interior B → ∃ ρ V, P ρ V ∧ LateAt X B ρ := by
  obtain ⟨Z, σ, W, L, hPW⟩ := exists_lim' hX P hP
  refine ⟨Z, band_of_lim L, fun C hC hf => ?_, fun B hB => ?_⟩
  · have hle : C.leave ∈ X.trace := (L.back .left).1 hC.2.1.1
    have hen : C.enter ∈ X.trace := (L.back .left).1 hC.1.1
    have hne : C.leave ≠ X.finish := fun e => hf (e ▸ frontier_subset_closure (N57_2Fin.enter_front hC).2)
    have ht : ft X C.leave < 1 := L.ft_lt hle hne
    obtain ⟨n, h1, h2, h3⟩ := ((L.stable ht).and (L.same _ ht)).exists
    have hCn := (h1 C le_rfl).2 hC
    have hlt := L.bk.lt hC
    have hs0 : C.leave ≠ X.start := fun e => by
      have h4 : ft X C.leave = 0 := le_antisymm (N4_1.firstTime_le mem0 (e ▸ rfl)) (ft_mem _ _).1
      rw [h4] at hlt
      exact not_lt.2 (ft_mem X C.enter).1 hlt
    refine ⟨σ n, ⟨L.pos n, L.lt n⟩, W n, L.band n, hPW n, hCn, ?_, fun s => tail_at L (N47_2Fin.contact_on s hC.2.1) hs0 (h3 s)⟩
    obtain ⟨k1, k2⟩ := L.d_in hCn
    have m1 := N4_1.firstTime_mem (X.part 0 (σ n)) {C.enter}
    have m2 := N4_1.firstTime_mem (X.part 0 (σ n)) {C.leave}
    have hle' : (X.part 0 (σ n)).firstTime {C.enter} ≤ (X.part 0 (σ n)).firstTime {C.leave} := by
      have e1 := L.ft_cut k1
      have e2 := L.ft_cut k2
      by_contra h
      have := mul_lt_mul_of_pos_left (not_le.1 h) (L.pos n)
      rw [← e1, ← e2] at this
      exact lt_asymm this hlt
    show (X.part 0 (σ n)).part _ _ = X.part _ _
    rw [part_cut X (L.mem n) m1 m2, ← L.ft_cut k1, ← L.ft_cut k2]
  · obtain ⟨n, hn⟩ := (L.late B hB).exists
    exact ⟨σ n, W n, hPW n, hn⟩

end IGBlueprint.Lib.N72_2Fin
