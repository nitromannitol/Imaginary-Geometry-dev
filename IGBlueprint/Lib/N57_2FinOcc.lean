import IGBlueprint.Lib.N57_2FinNr
import IGBlueprint.Lib.N54_1FinHit

/-!
# Node 57.2: the banks occupy the cover

`occ_of`: the banks of the lift of `r` satisfy all clauses of `occupiedAt`, if there are separating times and later banks (`Stp`) arbitrarily early.
Each clause is about finitely many points or about the target; after one early separating time it is the clause for the later banks.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

/-! ### The cover on the half-plane -/

theorem cov_open (v : ℂ) {V : Set Sph} (hV : IsOpen V) (hs : V ⊆ half) : IsOpen (coverDisk v '' V) := by
  have h1 : IsOpen (wc '' V) := by
    have e : wc '' V = (OnePoint.some : ℂ → Sph) ⁻¹' (exchange ⁻¹' V) := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩
        show wp (wc x) ∈ V
        rwa [wp_wc (half_ne (hs hx))]
      · intro hw; exact ⟨wp w, hw, wc_wp w⟩
    rw [e]; exact (hV.preimage N17_2Rev.continuous_exchange).preimage OnePoint.continuous_coe
  have e : coverDisk v '' V = (OnePoint.some : ℂ → Sph) '' ((fun z => cis (2 * v.arg) * z) '' (Complex.exp '' ((fun z => Complex.I * z) '' (wc '' V)))) := by
    simp only [image_image]
    refine image_congr fun x hx => ?_
    conv_lhs => rw [← wp_wc (half_ne (hs hx)), cover_wp]
    rfl
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ ((show IsOpenMap fun z : ℂ => cis (2 * v.arg) * z from isOpenMap_smul₀ (N60_2Fin.cis_ne _)) _ (Complex.isOpenMap_exp _ ((show IsOpenMap fun z : ℂ => Complex.I * z from isOpenMap_smul₀ Complex.I_ne_zero) _ h1)))

theorem cov_disc (v : ℂ) {x : Sph} (hx : x ∈ half) : coverDisk v x ∈ disc := by
  rw [← wp_wc (half_ne hx), cover_wp]
  refine ⟨_, ?_, rfl⟩
  show _ ∈ ball (0:ℂ) 1
  rw [mem_ball_zero_iff, norm_mul, N23_1Fin.norm_exp_I_mul]
  have h1 : ‖cis (2 * v.arg)‖ = 1 := by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * v.arg)
  rw [h1, one_mul, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (half_wc hx)

theorem cov_zero (v : ℂ) : coverDisk v (pt 0) = pt 0 := by unfold coverDisk; rw [ite_eq_left rfl]

theorem cov_ne (v : ℂ) {x : Sph} (hx : x ≠ pt 0) : coverDisk v x ≠ pt 0 := fun e => by
  rw [← wp_wc hx, cover_wp] at e
  exact mul_ne_zero (N60_2Fin.cis_ne _) (Complex.exp_ne_zero _) (OnePoint.coe_injective e)

theorem cov_cont (v : ℂ) {x : Sph} (hx : x ≠ pt 0) : ContinuousAt (coverDisk v) x := by
  have h1 : coverDisk v =ᶠ[𝓝 x] fun y => pt (cis (2 * v.arg) * N59_2Fin.ex y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact N59_2Fin.coverDisk_ex v hy
  exact ((OnePoint.continuous_coe.continuousAt).comp (continuousAt_const.mul (N59_2Fin.continuousAt_ex hx))).congr h1.symm

/-- An open connected set with its boundary in `R` is a component. -/
theorem comp_of {A R U : Set Sph} (hU : IsConnected U) (ho : IsOpen U) (hs : U ⊆ A \ R) (hc : closure U ⊆ U ∪ R) : IsComp (A \ R) U := by
  obtain ⟨z, hz⟩ := hU.1
  refine ⟨z, hs hz, Subset.antisymm (hU.2.subset_connectedComponentIn hz hs) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho ⟨z, mem_connectedComponentIn (hs hz), hz⟩ fun w hw => ?_
  exact (hc hw.1).resolve_right (connectedComponentIn_subset _ _ hw.2).2

/-! ### One early separating time -/

/-- Later banks and a separating time after them. -/
structure Lo (r : Radial) (T t : ℝ≥0) (r' : Radial) (v' : ℂ) (Z' : BankPair) (κ' : ℝ≥0 → ℝ) : Prop where
  S : Stp r T r' v' Z'
  k' : Kap r' κ'
  pos : 0 < t
  cut : Rcut r (T + t)

variable {r r' : Radial} {T t : ℝ≥0} {v v' : ℂ} {Z Z' : BankPair} {κ κ' : ℝ≥0 → ℝ}

theorem pick (k : Kap r κ) (hc : ∀ ε > 0, ∃ t < ε, Rcut r t) (hS : ∀ ε > 0, ∃ T < ε, ∃ r' v' Z', Stp r T r' v' Z') {ε : ℝ} (hε : 0 < ε) :
    ∃ T t r' v' Z' κ', Lo r T t r' v' Z' κ' ∧ κ (T + t) < ε := by
  obtain ⟨u, hu⟩ := k.surj (min ε (1/2)) ⟨(lt_min hε (by norm_num)).le, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hu0 : 0 < u := by rw [← k.mono.lt_iff_lt, k.zero, hu]; exact lt_min hε (by norm_num)
  obtain ⟨t, ht, hct⟩ := hc u hu0
  obtain ⟨T, hT, r', v', Z', S⟩ := hS t hct.1
  obtain ⟨κ', k'⟩ := exists_kap S.whole S.gen
  have e : T + (t - T) = t := add_tsub_cancel_of_le hT.le
  exact ⟨T, t - T, r', v', Z', κ', ⟨S, k', tsub_pos_of_lt hT, by rw [e]; exact hct⟩, by rw [e]; exact (k.mono ht).trans_le (hu ▸ min_le_left _ _)⟩

/-- What is known after the separating time: `B` are the later banks, cut. -/
structure Img (Z B Z' : BankPair) (X : Curve) (a : ℝ) (φ : SphereMap) : Prop where
  cut : Cut X.run a
  eq : ∀ s, Tb Z X a s = (B s).map φ
  disks : (Tb Z X a).disks = (fun C => C.image φ) '' B.disks
  closed : (Tb Z X a).closed = φ '' B.closed
  emb : Emb φ B B.disks
  subD : B.disks ⊆ Z'.disks
  subC : B.closed ⊆ Z'.closed
  subT : ∀ s, (B s).trace ⊆ (Z' s).trace
  half : B.closed ⊆ closure half
  near : ∃ O, IsOpen O ∧ pt 0 ∈ O ∧ ∀ s, ∀ w ∈ (Z' s).trace, w ∈ O → w ∈ (B s).trace

theorem img (hw : Whole r) (hA : AllGen r.W) (hZ : Is Z (liftC r)) (k : Kap r κ) (L : Lo r T t r' v' Z' κ') :
    Img Z (Tb Z' (liftC r') (κ' t)) Z' (liftC r) (κ (T + t)) (Ph r.W T) := by
  have hcut := L.k'.cut_later hA L.S.gen L.S.later L.S.whole L.pos L.cut
  have e := L.S.same hw hA hZ k L.k' L.pos L.cut
  obtain ⟨-, h2, h3, h4⟩ := L.S.bk hA k L.k' L.pos L.cut
  obtain ⟨h5, h6, h7⟩ := L.S.is.tb hcut
  have hf : (liftC r').finish = pt 0 := lift_end L.S.gen L.S.whole
  obtain ⟨O, hO, h8, -, h9⟩ := near_tb L.S.is hf hcut
  have hP := pre_of_ordered L.S.is.ord
  have t' := trunc_tb (ends_of L.S.is.ord) hcut (bank_through hP hcut)
  exact ⟨k.cut hA hw L.cut, fun s => by rw [e]; rfl, by rw [e]; exact h2, by rw [e]; exact h3, h4, fun C hC => ((h6 ▸ hC : C ∈ late _ _ _)).1, h7,
    trunc_sub hP t', h5.sub, O, hO, h8, h9⟩

/-- **The glued banks occupy the cover.** -/
theorem occ_of (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 2 * v.arg) (hZ : Is Z (liftC r)) (hc : ∀ ε > 0, ∃ t < ε, Rcut r t)
    (hS : ∀ ε > 0, ∃ T < ε, ∃ r' v' Z', Stp r T r' v' Z') : Z.occupiedAt v (liftC r) := by
  obtain ⟨κ, k⟩ := exists_kap hw hA
  have hP := pre_of_ordered hZ.ord
  have hE := ends_of hZ.ord
  have hf : (liftC r).finish = pt 0 := lift_end hA hw
  have hstart : (liftC r).start = pole := by
    have h1 := k.run 0
    rw [k.zero, lc_zero hA, wp_zero] at h1; exact h1
  have hs := fun s => (hP.walk s).1
  have hst : ∀ s, (Z s).start = pt 0 := fun s => (hP.walk s).2.1.trans hf
  have hcK : IsClosed Z.closed := band_closed Z
  have hlast : ∀ C ∈ Z.disks, 0 < C.last (liftC r) := fun C hC =>
    (fmem _ _).1.trans_lt (hP.tiled.1 C hC).2.2.2.1
  -- the facts after one separating time
  have hpt : ∀ {φ : SphereMap} {B : BankPair} {T : ℝ≥0}, B.closed ⊆ closure half → φ = Ph r.W T → ∀ x ∈ B.closed, φ x = pt 0 → x = pt 0 :=
    fun _ e x _ h => by rw [e] at h; exact Ph_ne.1 h
  -- injective on the disks
  have hinj : InjOn (coverDisk v) Z.occupied := by
    intro x hx y hy e
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.1 hy
    obtain ⟨T, t, r', v', Z', κ', L, hlt⟩ := pick k hc hS (lt_min (hlast C hC) (hlast D hD))
    have M := img hw hA hZ k L
    have hC' := disk_early hZ M.cut hC (hlt.trans_le (min_le_left _ _))
    have hD' := disk_early hZ M.cut hD (hlt.trans_le (min_le_right _ _))
    rw [M.disks] at hC' hD'
    obtain ⟨C', hC', rfl⟩ := hC'
    obtain ⟨D', hD', rfl⟩ := hD'
    obtain ⟨x', hx', rfl⟩ := hxC
    obtain ⟨y', hy', rfl⟩ := hyD
    have m1 := L.S.is.disk _ (M.subD hC') hx'
    have m2 := L.S.is.disk _ (M.subD hD') hy'
    have h1 := cov_inj hA h0 (v' := v') m1 (subset_closure m2) (half_ne m2) e
    rw [L.S.occ.2.2.1 (mem_iUnion₂.2 ⟨_, M.subD hC', hx'⟩) (mem_iUnion₂.2 ⟨_, M.subD hD', hy'⟩) h1]
  -- continuous on the band
  have hcont : ContinuousOn (coverDisk v) Z.closed := by
    intro x hx
    by_cases hx0 : x = pt 0
    · subst hx0
      obtain ⟨T, t, r', v', Z', κ', L, -⟩ := pick k hc hS one_pos
      have M := img hw hA hZ k L
      obtain ⟨O, hO, h1, h2, -⟩ := near_tb hZ hf M.cut
      intro N hN
      rw [cov_zero] at hN
      obtain ⟨N', hN', hNo, hN0⟩ := mem_nhds_iff.1 hN
      have hB := band_closed (Tb Z' (liftC r') (κ' t))
      have hg : ContinuousOn (fun x => coverDisk v (Ph r.W T x)) (Tb Z' (liftC r') (κ' t)).closed := by
        have hr : ContinuousOn (radialInv r.W T) (closure D) := (hA.gen0 T).1
        have h3 : ∀ x ∈ (Tb Z' (liftC r') (κ' t)).closed, ∃ z ∈ closure D, coverDisk v' x = pt z := fun x hx => by
          by_cases h : x = pt 0
          · exact ⟨0, subset_closure (mem_ball_self one_pos), by rw [h]; exact cov_zero v'⟩
          · have h4 := wc_im h (M.half hx)
            refine ⟨_, ?_, by conv_lhs => rw [← wp_wc h, cover_wp]⟩
            rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_mul, N23_1Fin.norm_exp_I_mul,
              show ‖cis (2 * v'.arg)‖ = 1 by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * v'.arg), one_mul, Real.exp_le_one_iff]
            linarith
        have h4 : ContinuousOn (fun x => value (coverDisk v' x)) (Tb Z' (liftC r') (κ' t)).closed := fun x hx => by
          obtain ⟨z, -, e⟩ := h3 x hx
          refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ (L.S.occ.2.1.mono M.subC x hx)
          rw [e]; exact N59_2Fin.continuousAt_value
        refine ContinuousOn.congr ?_ fun x hx => cov_ph hA h0 (v' := v') x (M.half hx)
        refine OnePoint.continuous_coe.comp_continuousOn (hr.comp (continuousOn_const.mul h4) fun x hx => ?_)
        obtain ⟨z, hz, e⟩ := h3 x hx
        rw [e, N59_2Fin.value_pt]
        rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz ⊢
        rw [norm_mul, show ‖cis (r.W T - 2 * v'.arg)‖ = 1 by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I (r.W T - 2 * v'.arg), one_mul]
        exact hz
      -- the bad points have a compact image
      have hbad := hg.preimage_isClosed_of_isClosed hB hNo.isClosed_compl
      have hq := (hbad.isCompact.image_of_continuousOn (M.emb.cont.mono inter_subset_left)).isClosed
      have h5 : pt 0 ∉ Ph r.W T '' ((Tb Z' (liftC r') (κ' t)).closed ∩ (fun x => coverDisk v (Ph r.W T x)) ⁻¹' N'ᶜ) := by
        rintro ⟨x, ⟨hx, hx'⟩, e⟩
        refine hx' ?_
        show coverDisk v (Ph r.W T x) ∈ N'
        rw [e, cov_zero]; exact hN0
      show coverDisk v ⁻¹' N ∈ 𝓝[Z.closed] (pt 0)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds h1), nhdsWithin_le_nhds (hq.isOpen_compl.mem_nhds h5)] with w hw hwO hwq
      have h6 := h2 w hw hwO
      rw [M.closed] at h6
      obtain ⟨x, hx, rfl⟩ := h6
      by_contra hn
      exact hwq ⟨x, ⟨hx, fun h => hn (hN' h)⟩, rfl⟩
    · exact (cov_cont v hx0).continuousWithinAt
  refine ⟨⟨hZ.ord, hZ.fill, hZ.sub, hZ.disk⟩, hcont, hinj, fun C hC => ?_, fun z hz _ _ => ?_, fun s => ?_, ?_⟩
  · -- the images of the disks are components
    have hU := disk_open hC
    have hUh := hZ.disk C hC
    refine comp_of ((disk_conn hC).image _ (hcont.mono fun x hx => Or.inl (mem_iUnion₂.2 ⟨C, hC, hx⟩))) (cov_open v hU hUh) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨cov_disc v (hUh hx), ?_⟩
      rintro ⟨q, hq, e⟩
      by_cases hq0 : q = pt 0
      · rw [hq0, cov_zero] at e; exact cov_ne v (half_ne (hUh hx)) e.symm
      by_cases hq1 : q = pole
      · have h1 := cov_disc v (hUh hx)
        rw [← e, hq1, ← wp_zero, cover_wp, mul_zero, Complex.exp_zero, mul_one] at h1
        obtain ⟨z, hz, e2⟩ := h1
        rw [OnePoint.coe_injective e2] at hz
        have h2 : ‖cis (2 * v.arg)‖ = 1 := by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * v.arg)
        have h3 := mem_ball_zero_iff.1 hz
        rw [h2] at h3; exact lt_irrefl _ h3
      obtain ⟨s, hs'⟩ := of_rim hq
      obtain ⟨δ, hδ, hr⟩ := reach_pt hE hs' (by rw [hstart]; exact hq1)
      obtain ⟨T, t, r', v', Z', κ', L, hlt⟩ := pick k hc hS (lt_min (hlast C hC) hδ)
      have M := img hw hA hZ k L
      have g : Good Z (liftC r) (κ (T + t)) := ⟨M.cut, bank_through hP M.cut, pre_of_ordered (hZ.tb M.cut).1.ord⟩
      have hC' := disk_early hZ M.cut hC (hlt.trans_le (min_le_left _ _))
      have hq' : q ∈ (Tb Z (liftC r) (κ (T + t)) s).trace := hr _ g (hlt.trans_le (min_le_right _ _))
      have hBs : (Tb Z' (liftC r') (κ' t) s).trace ⊆ (Tb Z' (liftC r') (κ' t)).closed := walk_closed s
      rw [M.eq, N54_1Fin.trace_map_on (M.emb.cont.mono hBs)] at hq'
      rw [M.disks] at hC'
      obtain ⟨C', hC', rfl⟩ := hC'
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨q', hq', rfl⟩ := hq'
      have m1 := L.S.is.disk _ (M.subD hC') hx'
      have hq0' : q' ≠ pt 0 := fun h => hq0 (Ph_ne.2 h)
      have h1 := cov_inj hA h0 (v' := v') m1 (M.half (hBs hq')) hq0' e.symm
      obtain ⟨z, hz, hz2⟩ := L.S.occ.2.2.2.1 C' (M.subD hC')
      have h2 : coverDisk v' x' ∈ connectedComponentIn (disc \ coverDisk v' '' Z'.rim) z := by rw [← hz2]; exact ⟨x', hx', rfl⟩
      exact (connectedComponentIn_subset _ _ h2).2 ⟨q', rim_of (M.subT s hq'), h1.symm⟩
    · have hcl := disk_closed hC
      have h1 : closure (coverDisk v '' C.U) ⊆ coverDisk v '' closure C.U :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono hcl)).isClosed
      refine h1.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxU : x ∈ C.U
      · exact Or.inl ⟨x, hxU, rfl⟩
      · exact Or.inr ⟨x, front_rim hC (by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩), rfl⟩
  · obtain ⟨u, hu⟩ := encard_eq_one.1 (hP.once z hz)
    have h1 : (liftC r).firstTime {z} ∈ (liftC r).times z := ⟨fmem _ _, first_run (rim_trace hP (Or.inl hz.1))⟩
    rw [hu] at h1 ⊢; rw [mem_singleton_iff.1 h1]
  · -- the banks start in the half-plane
    obtain ⟨T, t, r', v', Z', κ', L, -⟩ := pick k hc hS one_pos
    have M := img hw hA hZ k L
    obtain ⟨O, hO, h1, -, h2⟩ := near_tb hZ hf M.cut
    have hf' : (Z' s).start = pt 0 := (L.S.is.ord.1 s).2.1.trans (lift_end L.S.gen L.S.whole)
    obtain ⟨O₁, hO₁, h3, h4⟩ := (near_int (L.S.is.ord.1 s).1).1 (L.S.occ.2.2.2.2.2.1 s)
    rw [hf'] at h3
    obtain ⟨O₂, hO₂, h5, h6⟩ := pull_near (band_closed _) M.emb.cont (hpt M.half rfl) hO₁ h3
    rw [near_int (hs s), hst]
    refine ⟨O ∩ O₂, hO.inter hO₂, ⟨h1, h5⟩, fun w hw hwO hw0 => ?_⟩
    have h7 := h2 s w hw hwO.1
    have hBs : (Tb Z' (liftC r') (κ' t) s).trace ⊆ (Tb Z' (liftC r') (κ' t)).closed := walk_closed s
    rw [M.eq, N54_1Fin.trace_map_on (M.emb.cont.mono hBs)] at h7
    obtain ⟨x, hx, rfl⟩ := h7
    exact Ph_half hA (h4 x (M.subT s hx) (h6 x (hBs hx) hwO.2) (by rw [hf']; exact fun e => hw0 (Ph_ne.2 e)))
  · -- contacts near the target
    obtain ⟨T, t, r', v', Z', κ', L, -⟩ := pick k hc hS one_pos
    have M := img hw hA hZ k L
    obtain ⟨O, hO, h1, h2⟩ := M.near
    have hf' : (Z' .left).start = pt 0 := (L.S.is.ord.1 _).2.1.trans (lift_end L.S.gen L.S.whole)
    have h3 := (near_con (L.S.is.ord.1 .left).1 (S := Z'.contacts) inter_subset_left).1 L.S.occ.2.2.2.2.2.2
    rw [hf'] at h3
    rw [near_con (hs .left) (S := Z.contacts) inter_subset_left, hst]
    intro N hN hN0
    have h4 : ContinuousWithinAt (Ph r.W T) (Tb Z' (liftC r') (κ' t)).closed (pt 0) :=
      ((Ph_cont hA).continuousWithinAt (by rw [← hf]; exact hZ.sub (walk_closed .left ⟨0, ⟨le_rfl, zero_le_one⟩, (hP.walk .left).2.1⟩))).mono M.half
    have h5 := h4 (by rw [Ph_zero]; exact hN.mem_nhds hN0 : N ∈ 𝓝 (Ph r.W T (pt 0)))
    obtain ⟨N₁, hN₁, h6, h7⟩ := mem_nhdsWithin.1 h5
    obtain ⟨w, hw, hwO, hw0⟩ := h3 (O ∩ N₁) (hO.inter hN₁) ⟨h1, h6⟩
    have h8 : ∀ s, w ∈ (Tb Z' (liftC r') (κ' t) s).trace := fun s => h2 s w (contact_on s hw) hwO.1
    have hsub := trunc_sub hP (trunc_tb hE M.cut (bank_through hP M.cut))
    have h9 : ∀ s, Ph r.W T w ∈ (Z s).trace := fun s => hsub s (by
      rw [M.eq, N54_1Fin.trace_map_on (M.emb.cont.mono (walk_closed s))]; exact ⟨w, h8 s, rfl⟩)
    exact ⟨_, ⟨h9 _, h9 _⟩, h7 ⟨hwO.2, walk_closed .left (h8 _)⟩, fun e => hw0 (Ph_ne.1 e)⟩

end IGBlueprint.Lib.N57_2Fin
