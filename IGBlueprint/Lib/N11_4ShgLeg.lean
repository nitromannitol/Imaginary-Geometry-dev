import IGBlueprint.Lib.N11_4ShgTrk
import IGBlueprint.Lib.N9_4FinCnjA

/-! # Node 11.4, the rule of a walk: the way along the flank to the next stop

`goes`: from a recorded point there is a way to a stop, inside the recorded part. `Same`: two flanks with the same recorded part. `leg_det`: then the ways from the
same point are the same. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y x' y' : Curve} {w w' : Wall} {φ φ' : SphereMap} {n : ℕ} {B Dm θ β θ' β' : ℝ}

theorem stop_unique {r r₁ r₂ : ℝ} (h : Stop Φ w φ r r₁) (h' : Stop Φ w φ r r₂) : r₁ = r₂ := by
  have key : ∀ {a b : ℝ}, Stop Φ w φ r a → Stop Φ w φ r b → ¬a < b := fun {a b} h h' hlt => by
    obtain ⟨h1, h2⟩ := h'.first a h.le hlt
    exact h.mem.elim (fun h3 => absurd h3 (not_lt.2 h1)) h2
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

/-- The parameters of the flank in the order of its times. -/
structure Par (Φ : Strand A) (y : Curve) (φ : SphereMap) (g : ℝ → ℝ) : Prop where
  mono : StrictMonoOn g (Ici 0)
  at_ : ∀ r, 0 ≤ r → g r ∈ Ico (0 : ℝ) 1 ∧ fh Φ y (g r) = fp (sd Φ) φ r
  onto : ∀ u ∈ Ico (0 : ℝ) 1, ∃ r, 0 ≤ r ∧ g r = u

theorem Par.mem {g : ℝ → ℝ} (P : Par Φ y φ g) {r : ℝ} (hr : 0 ≤ r) : g r ∈ I := ⟨(P.at_ r hr).1.1, (P.at_ r hr).1.2.le⟩

theorem exists_par (hy : Before Φ y) (hx : Middle x) (b : BedOf Φ x y w φ) : ∃ g, Par Φ y φ g := by
  obtain ⟨g, h1, h2, h3⟩ := par hy hx b
  exact ⟨g, h1, h2, h3⟩

/-- **From a recorded point there is a way to a stop.** -/
theorem goes (hp : Φ.p.valid) (G : Geo Φ) (ok : Φ.OK Dm) (hy : Before Φ y) (hx : Middle x) (b : Bd Φ w φ n B x y) (T : Trk Φ y θ β) {g : ℝ → ℝ}
    (P : Par Φ y φ g) {r₀ : ℝ} (h0 : 0 ≤ r₀) (h1 : g r₀ ≤ β) : ∃ r₁, Stop Φ w φ r₀ r₁ ∧ g r₁ ≤ β := by
  obtain ⟨R, hR, eR⟩ := P.onto β ⟨T.lo.trans T.lt.le, T.hi⟩
  have hR0 : 0 < R := by
    rcases hR.eq_or_lt with h | h
    · subst h
      obtain ⟨z, hz, ez⟩ := P.onto θ ⟨T.lo, T.lt.trans T.hi⟩
      have := P.mono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz
      linarith [T.lt]
    · exact h
  have hrR : r₀ ≤ R := (P.mono.le_iff_le h0 hR).1 (by rw [eR]; exact h1)
  set S : Set ℝ := {q | r₀ ≤ q ∧ (0 < w.val q ∨ fp (sd Φ) φ q ∈ Φ.V Φ.b)} with hS
  have RS : R ∈ S := by
    refine ⟨hrR, ?_⟩
    have e1 : fh Φ y β = fp (sd Φ) φ R := by rw [← eR]; exact (P.at_ R hR).2
    rcases T.stop with h | h
    · exact Or.inr (e1 ▸ h)
    · refine Or.inl ?_
      have h2 : fp (sd Φ) φ R ∈ wnd Φ Φ.b := e1 ▸ T.nb β ⟨le_rfl, T.hi.le⟩
      rw [N11_4Sha.val_read hp hx b hR0 (N11_4Sha.win_cst hp G ok hy hx b hR0 h2), ← e1]; exact h
  have bS : BddBelow S := ⟨r₀, fun q hq => hq.1⟩
  have s0 : r₀ ≤ sInf S := le_csInf ⟨R, RS⟩ fun q hq => hq.1
  have sR : sInf S ≤ R := csInf_le bS RS
  have sS : sInf S ∈ S := by
    by_contra hn
    have h2 : w.val (sInf S) ≤ 0 ∧ fp (sd Φ) φ (sInf S) ∉ Φ.V Φ.b := by
      constructor
      · by_contra h; exact hn ⟨s0, Or.inl (not_le.1 h)⟩
      · intro h; exact hn ⟨s0, Or.inr h⟩
    have h3 : ∀ᶠ q in 𝓝[>] (sInf S), q ∉ S := by
      filter_upwards [N11_4Sha.right_ev w (sInf S), ((N11_4Sha.fp_cont hx b.bed).continuousAt.eventually ((G.V_closed Φ.b).isOpen_compl.mem_nhds h2.2)).filter_mono
        nhdsWithin_le_nhds] with q h4 h5 h6
      exact h6.2.elim (fun h7 => absurd h7 (not_lt.2 (h4 ▸ h2.1))) h5
    obtain ⟨u, hu, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
    obtain ⟨q, hq, hqu⟩ := exists_lt_of_csInf_lt ⟨R, RS⟩ hu
    have h5 : sInf S < q := lt_of_le_of_ne (csInf_le bS hq) fun e => hn (e ▸ hq)
    exact h4 ⟨h5, hqu⟩ hq
  refine ⟨sInf S, ⟨s0, sS.2, fun q h2 h3 => ?_⟩, ?_⟩
  · have h4 : q ∉ S := fun h => absurd (csInf_le bS h) (not_le.2 h3)
    exact ⟨not_lt.1 fun h => h4 ⟨h2, Or.inl h⟩, fun h => h4 ⟨h2, Or.inr h⟩⟩
  · rw [← eR]; exact P.mono.monotoneOn (h0.trans s0) hR sR

/-- Two parametrized flanks with the same recorded part. -/
structure Same (Φ : Strand A) (y y' : Curve) (φ φ' : SphereMap) (g g' : ℝ → ℝ) (θ β θ' β' : ℝ) : Prop where
  by_ : Before Φ y
  by' : Before Φ y'
  P : Par Φ y φ g
  P' : Par Φ y' φ' g'
  T : Trk Φ y θ β
  T' : Trk Φ y' θ' β'
  eq : seg (fh Φ y) θ β = seg (fh Φ y') θ' β'

theorem Same.symm {g g' : ℝ → ℝ} (S : Same Φ y y' φ φ' g g' θ β θ' β') : Same Φ y' y φ' φ g' g θ' β' θ β := ⟨S.by', S.by_, S.P', S.P, S.T', S.T, S.eq.symm⟩

section
variable {g g' : ℝ → ℝ} (S : Same Φ y y' φ φ' g g' θ β θ' β')
include S

/-- The point of the second flank. -/
theorem Same.move {r : ℝ} (hr : 0 ≤ r) (h : g r ∈ Icc θ β) : ∃ r', 0 ≤ r' ∧ g' r' ∈ Icc θ' β' ∧ fp (sd Φ) φ r = fp (sd Φ) φ' r' := by
  have F := flk S.by_
  have F' := flk S.by'
  obtain ⟨u, hu, e, -⟩ := seg_move F.cont F'.cont S.T.memθ S.T.memβ S.T'.memθ S.T'.memβ S.T'.lt.le S.eq h
  obtain ⟨r', hr', er⟩ := S.P'.onto u ⟨S.T'.lo.trans hu.1, hu.2.trans_lt S.T'.hi⟩
  refine ⟨r', hr', er ▸ hu, ?_⟩
  rw [← (S.P.at_ r hr).2, ← (S.P'.at_ r' hr').2, er, e]

/-- The order of the points is the same. -/
theorem Same.le {r s r' s' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hs : 0 ≤ s) (hs' : 0 ≤ s') (h : g r ∈ Icc θ β) (h1 : g s ∈ Icc θ β) (e : fp (sd Φ) φ r = fp (sd Φ) φ' r')
    (e1 : fp (sd Φ) φ s = fp (sd Φ) φ' s') (hle : r ≤ s) : r' ≤ s' := by
  have F := flk S.by_
  have F' := flk S.by'
  obtain ⟨u, hu, e2, -, e3⟩ := seg_move F.cont F'.cont S.T.memθ S.T.memβ S.T'.memθ S.T'.memβ S.T'.lt.le S.eq h
  have uI : u ∈ I := mem_I S.T'.memθ S.T'.memβ hu
  have hu' : u = g' r' := F'.inj uI (S.P'.mem hr') (by rw [← e2, (S.P.at_ r hr).2, (S.P'.at_ r' hr').2, e])
  obtain ⟨v, hv, e4, -⟩ := seg_move F.cont F'.cont (S.P.mem hr) S.T.memβ uI S.T'.memβ hu.2 e3 ⟨S.P.mono.monotoneOn hr hs hle, h1.2⟩
  have hv' : v = g' s' := F'.inj (mem_I uI S.T'.memβ hv) (S.P'.mem hs') (by rw [← e4, (S.P.at_ s hs).2, (S.P'.at_ s' hs').2, e1])
  exact (S.P'.mono.le_iff_le hr' hs').1 (by rw [← hu', ← hv']; exact hv.1)

/-- The second flank does not pass the stop of the first one. -/
theorem Same.first (b : Bd Φ w φ n B x y) (b' : Bd Φ w' φ' n B x' y')
    {r₀ r₁ r₀' r₁' s' : ℝ} (h0 : 0 ≤ r₀) (h0' : 0 ≤ r₀') (m0 : g r₀ ∈ Icc θ β) (e0 : fp (sd Φ) φ r₀ = fp (sd Φ) φ' r₀') (h : Stop Φ w φ r₀ r₁)
    (h' : Stop Φ w' φ' r₀' r₁') (m1 : g r₁ ≤ β) (m1' : g' r₁' ≤ β') (hs' : 0 ≤ s') (e1 : fp (sd Φ) φ r₁ = fp (sd Φ) φ' s') : ¬s' < r₁' := by
  intro hlt
  have h1 : 0 ≤ r₁ := h0.trans h.le
  have h1' : 0 ≤ r₁' := h0'.trans h'.le
  have k0 : g r₁ ∈ Icc θ β := ⟨m0.1.trans (S.P.mono.monotoneOn h0 h1 h.le), m1⟩
  have k1 : r₀' ≤ s' := S.le h0 h0' h1 hs' m0 k0 e0 e1 h.le
  obtain ⟨v1, v2⟩ := h'.first s' k1 hlt
  have v3 : 0 < w.val r₁ := h.mem.resolve_right fun h2 => v2 (e1 ▸ h2)
  have m0' : g' r₀' ∈ Icc θ' β' := by
    obtain ⟨z, hz, hz1, hz2⟩ := S.move h0 m0
    have F' := flk S.by'
    have := F'.inj (S.P'.mem hz) (S.P'.mem h0') (by rw [(S.P'.at_ z hz).2, (S.P'.at_ _ h0').2, ← hz2, e0])
    exact this ▸ hz1
  have k0' : g' r₁' ∈ Icc θ' β' := ⟨m0'.1.trans (S.P'.mono.monotoneOn h0' h1' h'.le), m1'⟩
  obtain ⟨t, ht, mt, et⟩ := S.symm.move h1' k0'
  have k2 : r₁ < t := by
    refine not_le.1 fun hle => ?_
    exact absurd (S.le ht h1' h1 hs' mt k0 et.symm e1 hle) (not_le.2 hlt)
  have fi : ∀ {a c : ℝ}, 0 ≤ a → 0 ≤ c → fp (sd Φ) φ a = fp (sd Φ) φ c → a = c := fun ha hc e => by
    refine S.P.mono.injOn ha hc ((flk S.by_).inj (S.P.mem ha) (S.P.mem hc) ?_)
    rw [(S.P.at_ _ ha).2, (S.P.at_ _ hc).2, e]
  have ev : ∀ᶠ q in 𝓝[>] r₁, ∀ i, fp (sd Φ) φ q ≠ fp (sd Φ) φ' (w'.pos i) := by
    rw [eventually_all]
    intro i
    by_cases hq : ∃ q, 0 ≤ q ∧ fp (sd Φ) φ q = fp (sd Φ) φ' (w'.pos i)
    · obtain ⟨q₀, hq₀, eq₀⟩ := hq
      have h2 : ∀ᶠ q in 𝓝[>] r₁, q ≠ q₀ := by
        by_cases h3 : q₀ = r₁
        · filter_upwards [self_mem_nhdsWithin] with q hq using fun e => (ne_of_gt hq) (e.trans h3)
        · exact (eventually_ne_nhds (Ne.symm h3)).filter_mono nhdsWithin_le_nhds
      filter_upwards [h2, self_mem_nhdsWithin] with q h3 h4 e
      exact h3 (fi (h1.trans (le_of_lt h4)) hq₀ (e.trans eq₀.symm))
    · filter_upwards [self_mem_nhdsWithin] with q h4 e
      exact hq ⟨q, h1.trans (le_of_lt h4), e⟩
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := ((N11_4Sha.right_ev w r₁).and (((N11_4Sha.off_pos w r₁).filter_mono (nhdsWithin_mono _ fun q hq => ne_of_gt hq)).and
    (ev.and (((gt_mem_nhds k2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)))).exists
  have q5 : r₁ < q := q5
  have q0 : 0 < q := h1.trans_lt q5
  have mq : g q ∈ Icc θ β := ⟨k0.1.trans (S.P.mono.monotoneOn h1 q0.le q5.le), (S.P.mono.monotoneOn q0.le ht q4.le).trans mt.2⟩
  obtain ⟨q', hq', mq', eq'⟩ := S.move q0.le mq
  have l1 : s' ≤ q' := S.le h1 hs' q0.le hq' k0 mq e1 eq' q5.le
  have l2 : q' < r₁' := by
    refine lt_of_le_of_ne (S.le q0.le hq' ht h1' mq mt eq' et.symm q4.le) fun e => ?_
    subst e
    exact q4.ne (fi q0.le ht (eq'.trans et))
  have q0' : 0 < q' := by
    refine lt_of_le_of_ne hq' fun e => ?_
    have : s' = q' := le_antisymm l1 (e ▸ hs')
    exact q5.ne (fi h1 q0.le (e1.trans (by rw [this, eq'])))
  have r1 := b.read q q0 q2
  have r2 := b'.read q' q0' fun i e => q3 i (by rw [eq', e])
  have r3 := (h'.first q' (k1.trans l1) l2).1
  rw [r2, ← eq', ← r1, q1] at r3
  exact absurd v3 (not_lt.2 r3)

end

end IGBlueprint.Lib.N11_4Shg
