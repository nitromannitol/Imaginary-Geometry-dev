07:49Z — Full PlaneRay lift/exit witness requested at 07:35Z is drafted in
downstream-25/full-exit-witness-proposal/{N22_1ProperExitWitness,N22_1ExitWitnessComplete}.lean.
The existing strict construction already proves the entire coded stopped
PlaneRay equality hread. Its source ray e is definitionally liftRay g i
by absoluteSampler, so retain i=x.1.2 rather than discard the drivers.
The strengthened exists_proper_exit_full_witness and exitFullWitness_of_unique
have the same full probability/source domination conclusion and ae
(Φ ω).1∈planeCont ∧ ∃ i : ℤ,(Φ ω).1=(liftRay (g ω) i).exitRay V.
The original exists_proper_exit_witness header is verbatim preserved and
its wrapper forgets the drivers using congrArg PlaneRay.η. The complete
unconditional exitFullWitness p hp uses existing local_exit_unique.
No new imports or premise. Existing strict APIs preserved. Pending actual
safe idle targeted build / original and strengthened imported audits.
Current 25.6 ticket admitted 07:44Z, immutable live source remains untouched.

08:31Z — Lead 08:20Z requested retaining exact probability and map equality.
Updated both prospective strong headers and proof: Measurable Φ ∧ Measurable g ∧
IsProbabilityMeasure ν ∧ ν.map Φ = exitJoint p m V U ∧ ν.map g ≪ p.rayLaw ∧
∀ᵐ ω ∂ν,(Φ ω).1∈planeCont ∧ ∃ i : ℤ,(Φ ω).1=(liftRay (g ω) i).exitRay V.
The same proof already had hνprob and hΦlaw; now keep both. The original
witness header remains verbatim, wrapper uses map equality for AC and
congrArg PlaneRay.η on the full record. Original exitWitness_of_unique and
exitWitness definitions byte-identical. No actual change or extra ticket.

08:56Z — The reviewed two-file stronger witness is now staged verbatim in the next immutable managed ticket `queue-25-0852`, original/strong four proper-witness declarations and two complete-witness declarations plus S22 root all individually imported for standard-only audits. Ticket submitted after verified partial25.6 pushes `3d78c873` and `4c97c810` and safe published-main sync. Waiting 12 ahead, RAM10G. Strong witness remains unverified until this ticket succeeds.

08:58Z — Lead independently accepts the exact two verified commits 3d78c873/4c97c810 for the 77th integration. All 14 approved proposal source files byte-match, 44 actual imported standard-only records, exact selected subset PASS21839, 77th preflight PASS. Keep live corrected next ticket immutable; full-witness integration proof call drafted on lead board N27_5ProperLogAssembly, using exact strengthened API. Continue 25.6 including actual retained same-field and terminal comparison.
