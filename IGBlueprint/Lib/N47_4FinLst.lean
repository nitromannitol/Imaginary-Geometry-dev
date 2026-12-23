import IGBlueprint.Lib.N47_4FinCht

/-!
# Node 47.4: the last cell of the limit

`Late'`: a sequence of late bands with good data in all cells. `rate`: a common rate for countably many eventual properties. `Late'.stage`: for a good chart
of the last cell of the limit, the last cells of the late bands and the changes of the charts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

/-- A common rate for countably many eventual properties. -/
theorem exists_rate {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, P k n) : ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ᶠ n in atTop, P (κ n) n := by
  classical
  have h1 : ∀ k, ∃ N, ∀ n ≥ N, P k n := fun k => eventually_atTop.1 (h k)
  choose N hN using h1
  refine ⟨fun n => Nat.findGreatest (fun k => N k ≤ n) n, tendsto_atTop.2 fun k => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max k (N k))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN _ n (Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn)

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve} {Y : ℕ → BankPair} {X' : ℕ → Curve} {τ : ℕ → Sph} {V : ℕ → Region}

/-- Late bands `Y n` with good data in all cells. -/
structure Lat (K : ℝ) (w : Word) (u : ℂ) (Z : BankPair) (X : Curve) (Y : ℕ → BankPair) (X' : ℕ → Curve) (τ : ℕ → Sph) (V : ℕ → Region) : Prop where
  hK : 4 < K
  lim : Rnd K u Z X (pt 0)
  band : ∀ n, Rnd K u (Y n) (X' n) (τ n)
  inn : ∀ n, V n ⊆ disc
  small : ∀ W ∈ 𝓝 (pt 0), ∀ᶠ n in atTop, V n ⊆ W
  join : ∀ n s, Joined (V n) (Z s) (Y n s)
  sub : ∀ n, (Y n).closed ⊆ Z.closed
  full : ∀ x ∈ Z.closed, x ≠ pt 0 → ∀ᶠ n in atTop, x ∈ (Y n).closed
  good : ∀ n, ∀ C ∈ (Y n).disks, ∃ R : RoundCell, R.valid K w u (Y n) C ∧ Strong R u (Y n)

/-- The point of the list in a region. -/
def lab (U : Region) : ℕ := sInf {i | pt (planeList i) ∈ U}

theorem lab_eq {U U' : Region} (h : U' ⊆ U) (h1 : pt (planeList (lab U)) ∈ U') : lab U' = lab U :=
  le_antisymm (Nat.sInf_le h1) (Nat.sInf_le (h (Nat.sInf_mem (s := {i | pt (planeList i) ∈ U'}) ⟨_, h1⟩)))

/-- A normalised chart of a cell. -/
theorem Rnd.exists_chart {X : Curve} {t : Sph} (h : Rnd K u Z X t) {C : Chamber} (hC : C ∈ Z.disks) :
    ∃ f, Z.fits C f ∧ ∃ z ∈ H, ‖z‖ = 1 ∧ f (pt z) = pt (planeList (lab C.U)) := by
  obtain ⟨f, hf, hb⟩ := hC.2.2.2
  have h1 : pt (planeList (lab C.U)) ∈ C.U := N47_2FinLaw.first_mem hf.1.1.1.2.1.1 hf.1.1.1.2.1.2.1 (h.no_pole hC)
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hf.1.1.1.2.2.1.surjOn h1
  have h0 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0 : ℝ) hz
  have hρ : 0 < ‖z‖ := norm_pos_iff.2 h0
  refine ⟨f ∘ dilation ‖z‖, ⟨N47_2FinLaw.strip_dil hf hρ, fun s => (N57_2Fin.bank_dil_eq hρ s).trans (hb s)⟩, ((‖z‖⁻¹ : ℝ) : ℂ) * z,
    N47_2FinLaw.dil_memH (inv_pos.2 hρ) hz, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hρ).le, inv_mul_cancel₀ hρ.ne']
  · show f (dilation ‖z‖ (pt _)) = _
    rw [N57_2Fin.dil_pt, ← e]
    congr 2
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ.ne', Complex.ofReal_one, one_mul]

/-- The set-up at one late band. -/
structure At (K : ℝ) (w : Word) (u : ℂ) (Y : BankPair) (T : Chamber) (f : SphereMap) (t : Sph) (z₀ : ℂ) (r : ℝ) (T' : Chamber) (Q : RoundCell) : Prop where
  mem : T' ∈ Y.disks
  leave : T'.leave = t
  valid : Q.valid K w u Y T'
  strong : Strong Q u Y
  tr : Trans (chg f Q.f) r
  fac : ∀ z ∈ Ann r, f (pt z) = Q.f (pt (chg f Q.f z))
  ray : ∀ s : Side, ∀ x ∈ s.ray, r < |x| → (chg f Q.f x).re ∈ s.ray
  keep : ‖chg f Q.f z₀‖ = 1

theorem At.big {Y : BankPair} {T T' : Chamber} {f : SphereMap} {t : Sph} {z₀ : ℂ} {r r' : ℝ} {Q : RoundCell} (h : At K w u Y T f t z₀ r T' Q) (hr : r ≤ r') :
    At K w u Y T f t z₀ r' T' Q := by
  have hsub : H ∩ {z : ℂ | r' < ‖z‖} ⊆ H ∩ {z : ℂ | r < ‖z‖} := fun z hz => ⟨hz.1, hr.trans_lt hz.2⟩
  refine ⟨h.mem, h.leave, h.valid, h.strong, ⟨h.tr.pos.trans_le hr, fun z hz hz' => h.tr.up z hz (hr.trans_lt hz'), fun x hx => h.tr.real x (hr.trans_lt hx),
    fun z hz => h.tr.nz z ⟨hz.1, hr.trans_lt hz.2⟩, h.tr.cont.mono fun z hz => ⟨hz.1, hr.trans_lt hz.2⟩,
    h.tr.hol.mono hsub, h.tr.inj.mono hsub, h.tr.far⟩,
    fun z hz => h.fac z ⟨hz.1, hr.trans_lt hz.2⟩, fun s x hx hx' => h.ray s x hx (hr.trans_lt hx'), h.keep⟩

/-- **The last cells of the late bands.** -/
theorem Lat.stage (L : Lat K w u Z X Y X' τ V) {T : Chamber} (hT : T ∈ Z.disks) (hTl : T.leave = pt 0) {f : SphereMap} (hf : Z.fits T f) {z₀ : ℂ}
    (hz₀ : z₀ ∈ H) (h1 : ‖z₀‖ = 1) (e₀ : f (pt z₀) = pt (planeList (lab T.U))) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ n in atTop, (∀ z ∈ closure H, f (pt z) ∈ V n → ‖z‖ ≤ r) ∧ ∃ T' Q, At K w u (Y n) T f (τ n) z₀ r T' Q := by
  have fcts : ContinuousOn f (closure half) := hf.1.1.1.2
  have f0 : f (pt 0) = pt 0 := hf.1.1.2.1.trans hTl
  -- the chart takes points off the half-disc away from the target
  have hW : (f '' (closure half ∩ (pt '' Metric.ball (0 : ℂ) r)ᶜ))ᶜ ∈ 𝓝 (pt 0) := by
    have hbo : IsOpen (pt '' Metric.ball (0 : ℂ) r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    have hcp : IsCompact (closure half ∩ (pt '' Metric.ball (0 : ℂ) r)ᶜ) := isClosed_closure.isCompact.inter_right hbo.isClosed_compl
    refine (hcp.image_of_continuousOn (fcts.mono inter_subset_left)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨x, ⟨hx, hx'⟩, e⟩
    refine hx' ⟨0, Metric.mem_ball_self hr, ?_⟩
    exact (hf.1.2 hx (N47_2FinLaw.pt_cl (clH.2 (by simp))) (e.trans f0.symm)).symm
  have hm : f (pt z₀) ∈ T.U := hf.1.1.1.1.2.2.1.mapsTo ⟨z₀, hz₀, rfl⟩
  have hm' : f (pt z₀) ∈ Z.closed := Or.inl (mem_iUnion₂.2 ⟨T, hT, hm⟩)
  have hm0 : f (pt z₀) ≠ pt 0 := fun e => by
    have := hf.1.2 (N47_2FinLaw.pt_cl (subset_closure hz₀)) (N47_2FinLaw.pt_cl (clH.2 (by simp))) (e.trans f0.symm)
    have h2 : z₀ = 0 := OnePoint.coe_injective this
    rw [h2] at hz₀; exact lt_irrefl (0 : ℝ) hz₀
  filter_upwards [L.small _ hW, L.full _ hm' hm0] with n a1 a2
  have hVf : ∀ z ∈ closure H, f (pt z) ∈ V n → ‖z‖ ≤ r := fun z hz hh => by
    by_contra hh'
    refine a1 hh ⟨pt z, ⟨N47_2FinLaw.pt_cl hz, ?_⟩, rfl⟩
    rintro ⟨y, hy, e⟩
    rw [OnePoint.coe_injective e, mem_ball_zero_iff] at hy
    exact hh' hy.le
  refine ⟨hVf, ?_⟩
  obtain ⟨T', E⟩ := end_cell L.lim.toBnd (L.band n).toBnd hT hTl hf hr (L.inn n) hVf (L.join n) (L.sub n) ⟨z₀, hz₀, by rw [h1]; exact hr1, a2⟩
  obtain ⟨Q, hQ, hS⟩ := L.good n T' E.mem
  have hedge : ∀ s : Side, ∀ x ∈ s.ray, r < |x| → f (realPt x) ∈ bank Q.f s := fun s x hx hx' => by rw [hQ.1.2 s]; exact E.edge s x hx hx'
  have hf' := hf.1
  rw [← E.enter] at hf'
  obtain ⟨k1, k2, k3⟩ := trans_of hf' hQ.1.1 (L.lim.no_pole hT) ((L.band n).no_pole E.mem) hr E.big hedge
  refine ⟨T', Q, E.mem, E.leave, hQ, hS, k1, k2, k3, ?_⟩
  obtain ⟨z₁, hz₁, h2, e₁⟩ := hQ.2.1
  have hl : lab T'.U = lab T.U := lab_eq E.sub (by rw [← e₀]; exact E.big z₀ hz₀ (by rw [h1]; exact hr1))
  have hA : z₀ ∈ Ann r := ⟨subset_closure hz₀, by rw [h1]; exact hr1⟩
  have h3 : Q.f (pt z₁) = Q.f (pt (chg f Q.f z₀)) := by
    rw [← k2 z₀ hA, e₀, ← hl]; exact e₁
  rw [← OnePoint.coe_injective (hQ.1.1.2 (N47_2FinLaw.pt_cl (subset_closure hz₁)) (N47_2FinLaw.pt_cl (k1.cl hA)) h3), h2]

end IGBlueprint.Lib.N47_4Fin
