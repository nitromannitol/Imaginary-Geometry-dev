import IGBlueprint.Lib.N30_1ClockSwitch
import IGBlueprint.Lib.N30_1RecordedFlattening
import IGBlueprint.CommonGate

/-! Convert the frozen two-visit local rule into the analytic contact
test for actual compact simple records in their canonical clocks. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1PassageContact

/-- At a noncrossing paired contact, a genuine directed flattening of
the receiver gives the required old-bank and no-switch test on a
simple recorded pair. The clock identifications are only local. -/
theorem contact_test_of_straight {c d : Curve} (hd : d.Simple)
    (hdfin : d.trace ⊆ pt '' (univ : Set ℂ))
    {a b : Passage} {s t r q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hp : a.pairedAt b s t) {f : Flattening} (hf : f.straight a s)
    (hn : ∀ e, ¬ a.crossesAt b s t e)
    {g h : ℝ → ℝ} (hg0 : g q = s) (hgc : ContinuousAt g q)
    (hh0 : h r = t) (hhc : ContinuousAt h r)
    {M : Set ℝ} (hM : M ∈ 𝓝 r) (hhm : StrictMonoOn h M)
    (hdlocal : ∀ᶠ u in 𝓝 q, value (d.run u) = a.pos (g u))
    (hclocal : ∀ᶠ u in 𝓝 r, value (c.run u) = b.pos (h u)) :
    ∃ (F : ℂ ≃ₜ ℂ) (N : Set ℂ), F 0 = value (c.run r) ∧ IsOpen N ∧ F 0 ∈ N ∧
      (∀ z ∈ N, z ∈ d.finiteTrace ↔ (F.symm z).im = 0) ∧
      ¬ ((∃ᶠ v in 𝓝[<] r, 0 < (F.symm (value (c.run v))).im) ∧
          ∃ᶠ v in 𝓝[>] r, (F.symm (value (c.run v))).im < 0) ∧
      ¬ ((∃ᶠ v in 𝓝[<] r, (F.symm (value (c.run v))).im < 0) ∧
          ∃ᶠ v in 𝓝[>] r, 0 < (F.symm (value (c.run v))).im) := by
  let w := value ∘ d.run
  have hd0 : w q = a.pos s := by
    change value (d.run q) = a.pos s
    have hq0 : value (d.run q) = a.pos (g q) := mem_of_mem_nhds (s := {u | value (d.run u) = a.pos (g u)}) hdlocal
    simpa only [hg0] using hq0
  have hc0 : value (c.run r) = b.pos t := by
    have hr0 : value (c.run r) = b.pos (h r) := mem_of_mem_nhds (s := {u | value (c.run u) = b.pos (h u)}) hclocal
    simpa only [hh0] using hr0
  have h0 : f.F (w q) = 0 := hd0 ▸ hf.2.1
  obtain ⟨K,hK,-,hKline⟩ := hf.2.2
  have hKg : ∀ᶠ u in 𝓝 q, g u ∈ K := hgc.tendsto.eventually (hg0.symm ▸ hK)
  have hline : ∀ᶠ u in 𝓝 q, (f.F (w u)).im = 0 := by
    filter_upwards [hdlocal,hKg] with u hu huK
    change (f.F (value (d.run u))).im = 0
    rw [hu]
    exact hKline _ huK
  obtain ⟨-,hwc,hwi,-,hwtrace,-⟩ := N30_1DiskExceptions.planar_record_data hd hdfin
  obtain ⟨N,hNo,hwN,hNe⟩ := N30_1RecordedFlattening.exists_real_bank_of_local_line hwc hwi hq f.F h0 hline
  have heq : f.F.symm 0 = w q := (f.F.symm_apply_eq.2 h0.symm)
  have heq' : f.F.symm 0 = value (c.run r) := heq.trans (hd0.trans (hp.2.2.trans hc0.symm))
  obtain ⟨hn₁,hn₂⟩ := N30_1ClockSwitch.no_switch_of_local_clock hp hf hn hh0 hhc hM hhm hclocal
  refine ⟨f.F.symm,N,heq',hNo,heq.symm ▸ hwN,?_ ,?_ ,?_⟩
  · intro z hz
    simpa only [← hwtrace,Homeomorph.symm_symm] using hNe z hz
  · simpa only [Homeomorph.symm_symm] using hn₁
  · simpa only [Homeomorph.symm_symm] using hn₂

/-- The signed half of the local two-visit rule supplies an actual
flattening whenever the two traversals have no coincident incoming
interval. -/
theorem exists_straight_of_localRule {O : Window} {H : Fld O} {k : ℝ}
    {T : GatePair → Set HField} {a b : Passage} {s t : ℝ}
    (h : LocalRule k T H a b s t) (hn : ¬ a.sameIn b s t) :
    ∃ f : Flattening, a.pairedAt b s t ∧ f.straight a s := by
  obtain ⟨e,v,hp,f,hf,-,-⟩ := (h.2.1 hn).2.1
  exact ⟨f,hp,hf⟩

end IGBlueprint.Lib.N30_1PassageContact
