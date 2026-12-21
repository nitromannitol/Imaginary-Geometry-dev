import IGBlueprint.Lib.N4_5Completed
import IGBlueprint.Lib.N4_5CompletedClosing
import IGBlueprint.Lib.N4_5CompletedCompact
import IGBlueprint.Lib.N4_5CompletedField
import IGBlueprint.Lib.N4_5CompletedMean
import IGBlueprint.Lib.N6_3AfterContact
import IGBlueprint.Lib.N6_3BWord
import IGBlueprint.Lib.N6_3CondLine
import IGBlueprint.Lib.N6_3CondPos
import IGBlueprint.Lib.N6_3Corridor
import IGBlueprint.Lib.N6_3CoverSet
import IGBlueprint.Lib.N6_3FinishMiss
import IGBlueprint.Lib.N6_3MergeAfter
import IGBlueprint.Lib.N6_3MergeTrace
import IGBlueprint.Lib.N6_3MissAfter
import IGBlueprint.Lib.N6_3PairedCoupling
import IGBlueprint.Lib.N6_3PocketReady
import IGBlueprint.Lib.N6_3PocketRecords
import IGBlueprint.Lib.N6_3PrefixTransfer
import IGBlueprint.Lib.N6_3StripMiss
import IGBlueprint.Lib.N6_3Transfer

#print axioms IGBlueprint.Lib.N4_5Completed.ae_condKernel_completed_pocket
#print axioms IGBlueprint.Lib.N4_5Completed.conditional_completed_pocket
#print axioms IGBlueprint.Lib.N4_5CompletedClosing.closing_eq_good
#print axioms IGBlueprint.Lib.N4_5CompletedCompact.mean_of_compacts_good
#print axioms IGBlueprint.Lib.N4_5CompletedField.pocket_field_of_char
#print axioms IGBlueprint.Lib.N4_5CompletedMean.ae_kernel_mean_conn_good
#print axioms IGBlueprint.Lib.N6_3AfterContact.after_contact
#print axioms IGBlueprint.Lib.N6_3AfterContact.exists_first_time
#print axioms IGBlueprint.Lib.N6_3BWord.seed_cum
#print axioms IGBlueprint.Lib.N6_3BWord.seed_ready
#print axioms IGBlueprint.Lib.N6_3CondLine.secondLine
#print axioms IGBlueprint.Lib.N6_3CondLine.measurable_secondLine
#print axioms IGBlueprint.Lib.N6_3CondLine.boundary_paired
#print axioms IGBlueprint.Lib.N6_3CondLine.pos_of_boundaryLines
#print axioms IGBlueprint.Lib.N6_3CondLine.pos_of_boundaryLines_condKernel
#print axioms IGBlueprint.Lib.N6_3CondPos.exists_kernel
#print axioms IGBlueprint.Lib.N6_3CondPos.map_eq_compProd
#print axioms IGBlueprint.Lib.N6_3CondPos.pos_of_compProd
#print axioms IGBlueprint.Lib.N6_3CondPos.pos_of_given
#print axioms IGBlueprint.Lib.N6_3CondPos.pos_of_condKernel
#print axioms IGBlueprint.Lib.N6_3CondPos.pos_of_pocketFields
#print axioms IGBlueprint.Lib.N6_3Corridor.launch41
#print axioms IGBlueprint.Lib.N6_3Corridor.semi
#print axioms IGBlueprint.Lib.N6_3Corridor.semi_re
#print axioms IGBlueprint.Lib.N6_3Corridor.semi_im
#print axioms IGBlueprint.Lib.N6_3Corridor.exists_semicircle
#print axioms IGBlueprint.Lib.N6_3Corridor.corridor_pos
#print axioms IGBlueprint.Lib.N6_3CoverSet.tailMiss
#print axioms IGBlueprint.Lib.N6_3CoverSet.disjoint_tail_iff
#print axioms IGBlueprint.Lib.N6_3CoverSet.measurableSet_tailMiss
#print axioms IGBlueprint.Lib.N6_3CoverSet.coverSet
#print axioms IGBlueprint.Lib.N6_3CoverSet.measurableSet_coverSet
#print axioms IGBlueprint.Lib.N6_3CoverSet.pocket_of_coverSet
#print axioms IGBlueprint.Lib.N6_3FinishMiss.legal_adjacent
#print axioms IGBlueprint.Lib.N6_3FinishMiss.ae_finish_of_missS
#print axioms IGBlueprint.Lib.N6_3MergeAfter.ae_trace_after_merge
#print axioms IGBlueprint.Lib.N6_3MergeTrace.trace_ct_sub
#print axioms IGBlueprint.Lib.N6_3MergeTrace.clock_pos_of_ne
#print axioms IGBlueprint.Lib.N6_3MergeTrace.trace_after_merge
#print axioms IGBlueprint.Lib.N6_3MissAfter.disjoint_of_merge
#print axioms IGBlueprint.Lib.N6_3PairedCoupling.ae_condKernel_of_ae
#print axioms IGBlueprint.Lib.N6_3PairedCoupling.recenter_zero
#print axioms IGBlueprint.Lib.N6_3PairedCoupling.gff_paired_zero
#print axioms IGBlueprint.Lib.N6_3PairedCoupling.ae_identify
#print axioms IGBlueprint.Lib.N6_3PocketReady.local_profile_of_heights
#print axioms IGBlueprint.Lib.N6_3PocketReady.right_pocket_ready
#print axioms IGBlueprint.Lib.N6_3PocketRecords.local_records_of_gff
#print axioms IGBlueprint.Lib.N6_3PocketRecords.pocket_gff_of_eligible
#print axioms IGBlueprint.Lib.N6_3PocketRecords.CompletedPocketLaw
#print axioms IGBlueprint.Lib.N6_3PocketRecords.ae_condKernel_of_conditional
#print axioms IGBlueprint.Lib.N6_3PocketRecords.pocket_law_of_heights
#print axioms IGBlueprint.Lib.N6_3PocketRecords.pocket_gff_of_heights
#print axioms IGBlueprint.Lib.N6_3PocketRecords.ae_completed_pocket_gff
#print axioms IGBlueprint.Lib.N6_3PrefixTransfer.safe_prefix_buffer_pre
#print axioms IGBlueprint.Lib.N6_3PrefixTransfer.prefix_transfer_trace_pre
#print axioms IGBlueprint.Lib.N6_3StripMiss.strip_eq
#print axioms IGBlueprint.Lib.N6_3StripMiss.isCompact_strip
#print axioms IGBlueprint.Lib.N6_3StripMiss.measurableSet_missS_strip
#print axioms IGBlueprint.Lib.N6_3StripMiss.strip_mono
#print axioms IGBlueprint.Lib.N6_3StripMiss.exists_missS_strip
#print axioms IGBlueprint.Lib.N6_3Transfer.prefix_transfer_trace
