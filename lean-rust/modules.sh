# Sourced by the native build and the independent proof check.
# Use the release options from Lean 4.24 share/lean/lean.mk for generated
# C, including the test-only mutants. Leave host code and test assertions alone.
generated_c_flags=(-fno-strict-aliasing -O3 -DNDEBUG)
runtime=(Blocks Digest Wire Platform Span Transfers Transport Stream Hex Fields Objects Segments Core History Journal LogReader Template Probe Publish JsonOutput
  Ledger Patch Graph Ancestry Edit Merge Transaction Main)
proofs=(Canonical CanonicalLog CanonicalObjects Reopen ReadTrace Durability Reservation
  Links Audit Exit Guard Guarantee Readability FreshView Readback Materialize Closure Publication Restart Admission Payload Placement FirstRead PatchCLI Retention EveryPath Manifest ThreeWay Parents InFlight Retry Reject Access Commands Responses Delivery Reply SameRestart Rejection Cut Interrupted Attempt Refusal PatchErrors Ordinary ProbeErrors PrepareErrors Cause Program Usage References Flatten Encoding StringLoop Unicode CodecCases Diagnostic BranchRace Failure Assembly Renames Handoff Projection Listed Visible Stages Root Progress Numbered Intern Reachable Edges Storage Installations NumericSessions Calls Probed Terminal Duplicate Preflight Candidates TreeTrials Permit Checked Decoded Prefetch Saved Submission PartialIO Invocation Logical Layers Reconstructed Observations Disk Seals Rebuilt Granted Receipts Slots Reserving Walking Production Prefixes Origins EarlierLinks SlotPrefix TreePrefix BothImages Applied Witness EditsApplied WritersApplied Recording WriterCLI Acknowledgements Families Paths WireHistory StoredHistory BothHistories BatchKeys Realize RoundTrip LogCodec CodecSummary Reach Scan PathEffects Query BuiltValues Available CatTrace Contents Payloads NamedAccess Renaming Correspondence Choices RefReplay WireIndex WireReply WireCheck WireFrame WireExtension WireMaps WireCache Attached WireOpening CheckPrefixes ScanVisits AuditTrace WireAnswer TraceFailure ManifestTrace ManifestExact FlattenStep MergeImages WireSeals SlotErrors Planning CandidateNames ObjectWalk Pointed PlannerWalk ReplayCursor GraphEdit NumericReach NumericBase ExecutableBase MergeSource TwoPass Revision BuildOrder StoreInput DirectoryInput Received Emitted Replacement OrderedInstall DispatchIO RootClaim CompilerCheck Existing ReadSuccess ReviewFields PublicationDecision GenesisOrder BranchDecision BranchReplay CacheProjection RecoveredCLI ReaderContract Utf8Loop Utf8Inverse EscapeScalar BlockBudget Schedule CompressionReplay EditDecision PatchDecision MergeDecision InterruptedInstall PreparedEffect ActualFrame Showing WriterEffects DispatchEffects WriterReturn WriterCut BarrierEffect JournalStep RetainedVersion VisibleRestart StaleReplay Reopened ReopenedFiles DecisionAt GenesisDecision ConflictFiles EditRejection PatchStage MergeStage CliPreflight ConflictCause CliConflict CliOutcome ArgvResult FixedApproval FixedDisk OrderedTrials AppliedEdit WriterReceipt EditReceipt PatchReceipt MergeReceipt BranchReceipt InitReceipt IRSafety EntryIR ClaimIO EntryClaim ReceiptIO)

check_proofs() {
    local out=$1 m
    # Keep a new .lean file from silently falling outside verification.
    diff -u <(printf '%s.lean\n' "${runtime[@]}" "${proofs[@]}" Kernel | LC_ALL=C sort) \
        <(printf '%s\n' *.lean | LC_ALL=C sort)
    for m in "${proofs[@]}"; do
        echo "checking $m"
        # The two UTF-8 loop proofs import private Lean 4.24 library definitions.
        if [[ $m == StringLoop || $m == Utf8Loop ]]; then
            lean -Dexperimental.module=true -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
        else
            lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
        fi
    done
    cat > "$out/Dependencies.lean" <<'EOF'
import Guarantee
import PatchCLI
import Retention
import EveryPath
import Manifest
import ThreeWay
import Parents
import InFlight
import Retry
import Reject
import Access
import Commands
import Responses
import Delivery
import Reply
import SameRestart
import Rejection
import Cut
import Interrupted
import Attempt
import Refusal
import PatchErrors
import Ordinary
import ProbeErrors
import PrepareErrors
import Cause
import Program
import Usage
import References
import Flatten
import Encoding
import StringLoop
import Unicode
import CodecCases
import Diagnostic
import BranchRace
import Failure
import Assembly
import Renames
import Handoff
import Span
import Template
import Stream
import Fields
import Hex
import Transfers
import Transport
import Progress
import Root
import Stages
import Visible
import Segments
import LogReader
import Listed
import Projection
import Numbered
import Intern
import Reachable
import Edges
import Storage
import Installations
import NumericSessions
import Calls
import Probed
import Terminal
import Duplicate
import Preflight
import Candidates
import TreeTrials
import Permit
import Checked
import Decoded
import Prefetch
import Saved
import Submission
import PartialIO
import Invocation
import Logical
import Layers
import Reconstructed
import Observations
import Disk
import Seals
import Rebuilt
import Granted
import Receipts
import Slots
import Reserving
import Walking
import Production
import Prefixes
import Origins
import EarlierLinks
import SlotPrefix
import TreePrefix
import BothImages
import Applied
import Witness
import EditsApplied
import WritersApplied
import Recording
import WriterCLI
import Acknowledgements
import Families
import Paths
import WireHistory
import StoredHistory
import BothHistories
import BatchKeys
import Realize
import RoundTrip
import LogCodec
import CodecSummary
import Reach
import Scan
import PathEffects
import Query
import BuiltValues
import Available
import CatTrace
import Contents
import Payloads
import NamedAccess
import Renaming
import Correspondence
import Choices
import RefReplay
import WireIndex
import WireReply
import WireCheck
import WireFrame
import WireExtension
import WireMaps
import WireCache
import Attached
import WireOpening
import CheckPrefixes
import ScanVisits
import AuditTrace
import WireAnswer
import TraceFailure
import ManifestTrace
import ManifestExact
import FlattenStep
import MergeImages
import WireSeals
import SlotErrors
import Planning
import CandidateNames
import ObjectWalk
import Pointed
import PlannerWalk
import ReplayCursor
import GraphEdit
import NumericReach
import NumericBase
import ExecutableBase
import MergeSource
import TwoPass
import Revision
import BuildOrder
import StoreInput
import DirectoryInput
import Received
import Emitted
import Replacement
import OrderedInstall
import DispatchIO
import RootClaim
import CompilerCheck
import Existing
import ReadSuccess
import ReviewFields
import PublicationDecision
import GenesisOrder
import BranchDecision
import BranchReplay
import CacheProjection
import RecoveredCLI
import ReaderContract
import Utf8Loop
import Utf8Inverse
import EscapeScalar
import BlockBudget
import Schedule
import CompressionReplay
import EditDecision
import PatchDecision
import MergeDecision
import InterruptedInstall
import PreparedEffect
import ActualFrame
import Showing
import WriterEffects
import DispatchEffects
import WriterReturn
import WriterCut
import BarrierEffect
import JournalStep
import RetainedVersion
import VisibleRestart
import StaleReplay
import Reopened
import ReopenedFiles
import DecisionAt
import GenesisDecision
import ConflictFiles
import EditRejection
import PatchStage
import MergeStage
import CliPreflight
import ConflictCause
import CliConflict
import CliOutcome
import ArgvResult
import FixedApproval
import FixedDisk
import OrderedTrials
import AppliedEdit
import WriterReceipt
import EditReceipt
import PatchReceipt
import MergeReceipt
import BranchReceipt
import InitReceipt
import IRSafety
import EntryIR
import ClaimIO
import EntryClaim
import ReceiptIO
#print axioms Tig.Probe.review
#print axioms Tig.Probe.edit_trace
#print axioms Tig.Probe.patch_trace
#print axioms Tig.Probe.merge_trace
#print axioms Tig.Probe.refused
#print axioms Tig.Probe.failed_blob
#print axioms Tig.Probe.saved
#print axioms Tig.Probe.broken
#print axioms Tig.Probe.failed_bucket
#print axioms Tig.Probe.Saved.attempts
#print axioms Tig.Probe.failed_prefix
#print axioms Tig.Probe.fetched
#print axioms Tig.Probe.collected
#print axioms Tig.Probe.failed_input
#print axioms Tig.Probe.Prefetched.keys
#print axioms Tig.Probe.Prefetched.distinct
#print axioms Tig.Probe.inputs
#print axioms Tig.Probe.distribute
#print axioms Tig.Probe.split_any
#print axioms Tig.Probe.decoded
#print axioms Tig.Probe.Decoded.success
#print axioms Tig.Probe.Decoded.failure
#print axioms Tig.Probe.target
#print axioms Tig.Probe.check_blobs
#print axioms Tig.Probe.check_buckets
#print axioms Tig.Probe.Children.first_failure
#print axioms Tig.Probe.Children.slots
#print axioms Tig.Probe.edit_calls
#print axioms Tig.Numbered.Permit.reopen
#print axioms Tig.Numbered.Permit.extended_rows
#print axioms Tig.Numbered.Permit.frame
#print axioms Tig.Numbered.Permit.fields
#print axioms Tig.Numbered.Permit.checked
#print axioms Tig.Numbered.Permit.planner
#print axioms Tig.rebuilt_slots
#print axioms Tig.Numbered.Permit.wrong_root
#print axioms Tig.Numbered.Permit.allowed
#print axioms Tig.Numbered.Permit.rows
#print axioms Tig.Numbered.Permit.passed
#print axioms Tig.Numbered.Permit.built
#print axioms Tig.Numbered.Permit.patch
#print axioms Tig.Numbered.Permit.merge
#print axioms Tig.Numbered.Permit.genesis
#print axioms Tig.Numbered.Permit.branch
#print axioms Tig.Numbered.Trial.Series.batch
#print axioms Tig.Numbered.Trial.Inside.numbered
#print axioms Tig.Numbered.Trial.bucket_step
#print axioms Tig.Numbered.Trial.bucket_fold
#print axioms Tig.Numbered.Trial.edit
#print axioms Tig.Numbered.Trial.patch
#print axioms Tig.Numbered.Trial.merge
#print axioms Tig.Numbered.Trial.genesis
#print axioms Tig.Numbered.Trial.branch
#print axioms Tig.Probe.split_run
#print axioms Tig.Numbered.Trial.proposed
#print axioms Tig.Numbered.Trial.decision_exact
#print axioms Tig.Numbered.Trial.tagged
#print axioms Tig.Numbered.Trial.Series.all
#print axioms Tig.Numbered.Trial.staged
#print axioms Tig.Probe.then_run
#print axioms Tig.Script.Runs.exhausted
#print axioms Tig.Patch.Spec.invalid_plan
#print axioms Tig.Patch.Spec.invalid_trace
#print axioms Tig.Patch.Spec.invalid_delivery
#print axioms Tig.Patch.Spec.member_duplicate
#print axioms Tig.Patch.Spec.repeated_iff
#print axioms Tig.Patch.Spec.duplicate_iff
#print axioms Tig.Transfer.Runs.terminal
#print axioms Tig.Transfer.consumed
#print axioms Tig.Transfer.failed_write
#print axioms Tig.Transfer.gives_up
#print axioms Tig.Delivered.transfer
#print axioms Tig.Probe.read_object
#print axioms Tig.Probe.reserved
#print axioms Tig.Probe.reuse
#print axioms Tig.Probe.Probed.absent
#print axioms Tig.Probe.leaf
#print axioms Tig.Probe.inserted
#print axioms Tig.Script.action_ask
#print axioms Tig.Script.single_realized
#print axioms Tig.Script.At.resume
#print axioms Tig.Script.At.prefix
#print axioms Tig.Script.At.finished
#print axioms Tig.Script.At.unique
#print axioms Tig.Script.issued
#print axioms Tig.Script.single_issued
#print axioms Tig.Script.At.issued
#print axioms Tig.Script.Issued.read_bytes
#print axioms Tig.Script.Issued.written
#print axioms Tig.Script.Direct.split
#print axioms Tig.Script.During.forced
#print axioms Tig.Script.Direct.unique
#print axioms Tig.Script.Issued.unique
#print axioms Tig.Script.Issued.read_cut
#print axioms Tig.Script.Issued.write_cut
#print axioms Tig.Script.Issuances.argv
#print axioms Tig.Script.At.extend
#print axioms Tig.Script.At.executing
#print axioms Tig.Script.At.pending
#print axioms Tig.Script.At.transfer
#print axioms Tig.root_contract
#print axioms Tig.Numbered.Graph.sound
#print axioms Tig.Numbered.Graph.scan
#print axioms Tig.Numbered.Graph.Object.lift
#print axioms Tig.Numbered.Graph.Object.test
#print axioms Tig.Numbered.Graph.extend
#print axioms Tig.Numbered.Graph.write_well
#print axioms Tig.Numbered.Graph.admissible
#print axioms Tig.Numbered.Graph.rescan
#print axioms Tig.Numbered.Graph.batch
#print axioms Tig.Numbered.Graph.previous
#print axioms Tig.Numbered.Graph.bucket
#print axioms Tig.Numbered.Graph.tree
#print axioms Tig.Numbered.Graph.accepted
#print axioms Tig.Numbered.Graph.other
#print axioms Tig.Numbered.Layers.keeps
#print axioms Tig.Numbered.Layers.overlay_valid
#print axioms Tig.Numbered.Layers.add_valid
#print axioms Tig.Numbered.Layers.included
#print axioms Tig.Numbered.Layers.blank
#print axioms Tig.Numbered.Layers.blob_index
#print axioms Tig.Numbered.Layers.bucket_index
#print axioms Tig.Numbered.Layers.keep_blobs
#print axioms Tig.Numbered.Layers.keep_parts
#print axioms Tig.Numbered.Layers.membership
#print axioms Tig.Numbered.Layers.indexed
#print axioms Tig.Numbered.Layers.exact_roots
#print axioms Tig.Numbered.Dictionary.Source.realize
#print axioms Tig.Numbered.Dictionary.Source.object
#print axioms Tig.Numbered.Dictionary.Leaf.indexed
#print axioms Tig.Numbered.Dictionary.Branch.indexed
#print axioms Tig.Numbered.Dictionary.Root.indexed
#print axioms Tig.Numbered.Dictionary.next_codes
#print axioms Tig.Numbered.Dictionary.reconstructed
#print axioms Tig.Numbered.Log.decision_eq
#print axioms Tig.Numbered.Log.stale
#print axioms Tig.Numbered.Log.pinned
#print axioms Tig.Numbered.Log.accepted
#print axioms Tig.Numbered.Log.sealed
#print axioms Tig.Numbered.Log.snapshot
#print axioms Tig.Numbered.Log.genesis
#print axioms Tig.Numbered.Log.branch
#print axioms Tig.Numbered.Log.update
#print axioms Tig.Numbered.Log.projected
#print axioms Tig.Numbered.Log.checked
#print axioms Tig.Numbered.Log.split_row
#print axioms Tig.Numbered.Log.legal
#print axioms Tig.Numbered.Log.valid
#print axioms Tig.Numbered.Log.found
#print axioms Tig.Numbered.Log.origin
#print axioms Tig.Numbered.Log.second
#print axioms Tig.Numbered.Log.complete
#print axioms Tig.Numbered.Log.sequence
#print axioms Tig.Numbered.Log.append
#print axioms Tig.Numbered.Disk.start
#print axioms Tig.Numbered.Disk.sound
#print axioms Tig.Numbered.Disk.restart
#print axioms Tig.Numbered.Disk.bound_after
#print axioms Tig.Numbered.Disk.commit
#print axioms Tig.Numbered.Disk.head_seen
#print axioms Tig.Numbered.Disk.introduce
#print axioms Tig.Numbered.Disk.parents
#print axioms Tig.Numbered.Dictionary.spelling
#print axioms Tig.Numbered.Dictionary.optional
#print axioms Tig.Numbered.Dictionary.sealed_row
#print axioms Tig.Numbered.Dictionary.rows_sealed
#print axioms Tig.Numbered.Dictionary.digests
#print axioms Tig.Numbered.Dictionary.published_seals
#print axioms Tig.Numbered.Dictionary.observations
#print axioms Tig.Numbered.Dictionary.roots_exact
#print axioms Tig.Numbered.Dictionary.anchored
#print axioms Tig.Numbered.Dictionary.rebuilt
#print axioms Tig.Numbered.Dictionary.recovered_disk
#print axioms Tig.Numbered.Dictionary.cli_recover
#print axioms Tig.Numbered.Grant.detached
#print axioms Tig.Numbered.Grant.allowed
#print axioms Tig.Numbered.Grant.gather
#print axioms Tig.Numbered.Grant.authorize_eq
#print axioms Tig.Numbered.Grant.proposal
#print axioms Tig.Numbered.Grant.transact
#print axioms Tig.Numbered.Grant.from_planner
#print axioms Tig.Numbered.Disk.keep
#print axioms Tig.Numbered.Disk.chain
#print axioms Tig.Numbered.Disk.survived
#print axioms Tig.Numbered.Disk.retained
#print axioms Tig.Numbered.Slots.rescan
#print axioms Tig.Numbered.Slots.validated
#print axioms Tig.Numbered.Slots.slot_index_agrees
#print axioms Tig.Numbered.Slots.compiled
#print axioms Tig.Numbered.Grant.refusal
#print axioms Tig.Numbered.Grant.initial
#print axioms Tig.Numbered.Grant.backing
#print axioms Tig.Numbered.Grant.Prepared.append
#print axioms Tig.Numbered.Grant.staged
#print axioms Tig.Extends.trans
#print axioms Tig.Fresh.empty
#print axioms Tig.Fresh.preserves
#print axioms Tig.Probe.Walk.join
#print axioms Tig.Probe.Reads.split
#print axioms Tig.Probe.Reads.stable
#print axioms Tig.Probe.Stable.between
#print axioms Tig.Probe.Stable.split
#print axioms Tig.Probe.Stable.probe
#print axioms Tig.Probe.Stable.inspect
#print axioms Tig.Probe.Stable.reservation
#print axioms Tig.Probe.Stable.reserve
#print axioms Tig.Probe.Probed.walk
#print axioms Tig.Probe.Decoded.walk
#print axioms Tig.Probe.walk
#print axioms Tig.Probe.walking
#print axioms Tig.Probe.Stage.unchanged
#print axioms Tig.Probe.Stage.then_stage
#print axioms Tig.Probe.Stage.prepare
#print axioms Tig.Probe.propose
#print axioms Tig.Probe.Prefetched.walk
#print axioms Tig.Probe.Children.walk
#print axioms Tig.Probe.series
#print axioms Tig.Probe.Saved.stage
#print axioms Tig.Probe.EditTrace.built
#print axioms Tig.Probe.Built.edit
#print axioms Tig.Probe.stored
#print axioms Tig.Probe.submitted
#print axioms Tig.Numbered.Grant.start
#print axioms Tig.Numbered.Grant.advance
#print axioms Tig.Numbered.Grant.matches_blob
#print axioms Tig.Numbered.Grant.files
#print axioms Tig.Numbered.Grant.registered
#print axioms Tig.Numbered.Grant.patch_files
#print axioms Tig.Probe.maps
#print axioms Tig.Probe.inserted_edge
#print axioms Tig.Probe.Outputs.split
#print axioms Tig.Probe.Outputs.cons
#print axioms Tig.Probe.Outputs.erase
#print axioms Tig.Probe.Saved.assembled
#print axioms Tig.Probe.dirty_tags
#print axioms Tig.Probe.Saved.untouched
#print axioms Tig.Probe.Saved.retained
#print axioms Tig.Probe.retained
#print axioms Tig.Probe.Probed.valid
#print axioms Tig.Probe.Prefetched.inputs
#print axioms Tig.Probe.inherited
#print axioms Tig.Probe.combine
#print axioms Tig.Probe.Decoded.backed
#print axioms Tig.Probe.Children.links
#print axioms Tig.Probe.blob_links
#print axioms Tig.Probe.bucket_links
#print axioms Tig.Probe.linked
#print axioms Tig.Probe.Saved.outputs
#print axioms Tig.Numbered.Grant.bucket_info
#print axioms Tig.Numbered.Grant.file_edges
#print axioms Tig.Numbered.Grant.matches_part
#print axioms Tig.Numbered.Grant.staged_slots
#print axioms Tig.Numbered.Grant.inherited
#print axioms Tig.Numbered.Grant.matches_tip
#print axioms Tig.Numbered.Grant.read_root
#print axioms Tig.Numbered.Grant.root_bytes
#print axioms Tig.Numbered.Grant.combine
#print axioms Tig.Numbered.Grant.edit
#print axioms Tig.Numbered.Dictionary.kept
#print axioms Tig.Numbered.Dictionary.interned_name
#print axioms Tig.Numbered.Dictionary.distinct
#print axioms Tig.Numbered.Dictionary.positive
#print axioms Tig.Numbered.Dictionary.CoversGraph.seen
#print axioms Tig.Numbered.Dictionary.located
#print axioms Tig.Numbered.Dictionary.graph_valid
#print axioms Tig.Numbered.Dictionary.complete
#print axioms Tig.Numbered.Dictionary.both
#print axioms Tig.Numbered.Dictionary.respects
#print axioms Tig.Numbered.Grant.restricted
#print axioms Tig.Numbered.Grant.observed
#print axioms Tig.Numbered.Grant.consistent
#print axioms Tig.Numbered.Grant.applied
#print axioms Tig.Numbered.Grant.projected
#print axioms Tig.Numbered.Grant.Tracks.project
#print axioms Tig.Numbered.Grant.Tracks.combine
#print axioms Tig.Numbered.Grant.evidence
#print axioms Tig.Numbered.Grant.Evidence.initial
#print axioms Tig.Numbered.Grant.digest_bound
#print axioms Tig.Numbered.Grant.Prepared.bounded
#print axioms Tig.Numbered.Grant.witness
#print axioms Tig.Numbered.Grant.Witness.within
#print axioms Tig.Numbered.Grant.applied_edit
#print axioms Tig.Numbered.Grant.patch
#print axioms Tig.Numbered.Grant.merge
#print axioms Tig.Numbered.Grant.Certified.within
#print axioms Tig.Numbered.Grant.layouts
#print axioms Tig.Numbered.Grant.genesis
#print axioms Tig.Numbered.Grant.branch
#print axioms Tig.Numbered.Grant.planner
#print axioms Tig.Step.persisted
#print axioms Tig.Finished.persisted
#print axioms Tig.Recording.boundary
#print axioms Tig.Recording.finished
#print axioms Tig.Recording.recorded
#print axioms Tig.Recording.last_sync
#print axioms Tig.Recording.complete
#print axioms Tig.Recording.acknowledged
#print axioms Tig.Writing.edited
#print axioms Tig.Writing.dispatched
#print axioms Tig.Writing.checked
#print axioms Tig.Writing.returned
#print axioms Tig.Writing.cli_write
#print axioms Tig.Writing.sent
#print axioms Tig.Writing.after_rename
#print axioms Tig.Writing.acknowledgement
#print axioms Tig.Writing.cli_durable
#print axioms Tig.Writing.retained
#print axioms Tig.Writing.both
#print axioms Tig.FileSessions.projects
#print axioms Tig.continuous
#print axioms Tig.Admitted.installs
#print axioms Tig.Recoverable.grow
#print axioms Tig.Continuity.locate
#print axioms Tig.Continuity.family
#print axioms Tig.Continuity.rows
#print axioms Tig.Continuity.complete
#print axioms Tig.Continuity.file_iff
#print axioms Tig.Continuity.Path.grow
#print axioms Tig.Continuity.Path.trans
#print axioms Tig.Continuity.Path.present
#print axioms Tig.Continuity.row
#print axioms Tig.Continuity.along
#print axioms Tig.Continuity.Path.chain
#print axioms Tig.Continuity.Family.listed
#print axioms Tig.Continuity.Family.acyclic
#print axioms Tig.Continuity.no_return
#print axioms Tig.Continuity.passed
#print axioms Tig.Continuity.Path.descendant
#print axioms Tig.Continuity.Wire.head_exact
#print axioms Tig.Continuity.Wire.audited
#print axioms Tig.Continuity.Wire.update
#print axioms Tig.Continuity.Wire.next_tip
#print axioms Tig.Continuity.Wire.keep
#print axioms Tig.Continuity.Wire.survived
#print axioms Tig.Continuity.Wire.reloaded
#print axioms Tig.Continuity.closed_iff
#print axioms Tig.Continuity.Closed.grow
#print axioms Tig.Continuity.connect
#print axioms Tig.Continuity.placed
#print axioms Tig.Continuity.renamed
#print axioms Tig.Continuity.projected
#print axioms Tig.Continuity.Along.grow
#print axioms Tig.Continuity.Along.publish
#print axioms Tig.Continuity.Along.keep
#print axioms Tig.Continuity.survived
#print axioms Tig.Continuity.reloaded
#print axioms Tig.Continuity.event_rows
#print axioms Tig.Continuity.previous
#print axioms Tig.Continuity.histories
#print axioms Tig.Continuity.both
#print axioms Tig.Continuity.retained
#print axioms Tig.Continuity.first_parent
#print axioms Tig.Continuity.moved
#print axioms Tig.Continuity.cli_stale_after
#print axioms Tig.Numbered.BatchKeys.last
#print axioms Tig.Numbered.BatchKeys.series
#print axioms Tig.Numbered.BatchKeys.files
#print axioms Tig.Numbered.BatchKeys.slots
#print axioms Tig.Numbered.BatchKeys.built
#print axioms Tig.Numbered.Realize.decoded
#print axioms Tig.Numbered.Realize.validated
#print axioms Tig.Numbered.Realize.canonical
#print axioms Tig.Numbered.Realize.blob_info
#print axioms Tig.Numbered.Realize.checked_bucket
#print axioms Tig.Numbered.Realize.source
#print axioms Tig.Numbered.Realize.leaf
#print axioms Tig.Numbered.Realize.branch
#print axioms Tig.Numbered.Realize.root
#print axioms Tig.RoundTrip.size
#print axioms Tig.RoundTrip.split_at
#print axioms Tig.field_exact
#print axioms Tig.text_exact
#print axioms Tig.RoundTrip.remove
#print axioms Tig.RoundTrip.tag_reader
#print axioms Tig.tag_exact
#print axioms Tig.RoundTrip.finish
#print axioms Tig.Packed.emit_exact
#print axioms Tig.RoundTrip.counted
#print axioms Tig.pairs_exact
#print axioms Tig.RoundTrip.bucket_roundtrip
#print axioms Tig.RoundTrip.bucket_slot
#print axioms Tig.snapshot_exact
#print axioms Tig.RoundTrip.bucket_exact
#print axioms Tig.RoundTrip.ordered_snapshot
#print axioms Tig.RoundTrip.snapshot_exact
#print axioms Tig.RoundTrip.truncated
#print axioms Tig.RoundTrip.unordered
#print axioms Tig.LogCodec.alphabet
#print axioms Tig.LogCodec.hex_text
#print axioms Tig.LogCodec.name_text
#print axioms Tig.address_valid
#print axioms Tig.LogCodec.piece
#print axioms Tig.LogCodec.options
#print axioms Tig.LogCodec.same_self
#print axioms Tig.LogCodec.initial
#print axioms Tig.LogCodec.advance
#print axioms Tig.LogCodec.extend
#print axioms Tig.LogCodec.anchored
#print axioms Tig.LogCodec.recognized
#print axioms Tig.LogCodec.appended
#print axioms Tig.LogCodec.packed
#print axioms Tig.CodecSummary.count_exact
#print axioms Tig.CodecSummary.exact_result
#print axioms Tig.CodecSummary.check_bucket
#print axioms Tig.CodecSummary.check_root
#print axioms Tig.CodecSummary.requires
#print axioms Tig.Scan.physical
#print axioms Tig.Scan.read
#print axioms Tig.Scan.decoded
#print axioms Tig.Scan.every
#print axioms Tig.Scan.Read.observed
#print axioms Tig.Scan.Blob.backed
#print axioms Tig.Scan.Bucket.backed
#print axioms Tig.Scan.Root.backed
#print axioms Tig.Scan.recovered
#print axioms Tig.Scan.keep_blob
#print axioms Tig.Extends.bucket
#print axioms Tig.Extends.tree
#print axioms Tig.Scan.last
#print axioms Tig.Scan.append
#print axioms Tig.Scan.branch
#print axioms Tig.Scan.initialized
#print axioms Tig.Scan.Within.split
#print axioms Tig.Scan.Within.decoded
#print axioms Tig.Scan.loop
#print axioms Tig.Scan.blobs
#print axioms Tig.Scan.buckets
#print axioms Tig.Scan.roots
#print axioms Tig.Scan.roots_walk
#print axioms Tig.Scan.complete
#print axioms Tig.Scan.audit
#print axioms Tig.PathEffects.equal_bytes
#print axioms Tig.PathEffects.before_all
#print axioms Tig.PathEffects.lookup_covered
#print axioms Tig.PathEffects.change_eq
#print axioms Tig.PathEffects.distinct
#print axioms Tig.PathEffects.sorted_alter
#print axioms Tig.PathEffects.sorted_put
#print axioms Tig.PathEffects.normalize
#print axioms Tig.PathEffects.one_edit
#print axioms Tig.PathEffects.applied
#print axioms Tig.PathEffects.selected
#print axioms Tig.PathEffects.routing
#print axioms Tig.PathEffects.routed
#print axioms Tig.set_effect
#print axioms Tig.all_effects
#print axioms Tig.PathEffects.value_at
#print axioms Tig.Query.shape
#print axioms Tig.Query.root_shape
#print axioms Tig.Query.bucket_shape
#print axioms Tig.Query.numeric_shape
#print axioms Tig.Query.located
#print axioms Tig.Query.observe_path
#print axioms Tig.Query.result
#print axioms Tig.Query.loaded
#print axioms Tig.Query.by_id
#print axioms Tig.Query.remembered
#print axioms Tig.Query.placement
#print axioms Tig.BuiltValues.steps
#print axioms Tig.BuiltValues.unique
#print axioms Tig.BuiltValues.matching
#print axioms Tig.BuiltValues.completed
#print axioms Tig.BuiltValues.assembled
#print axioms Tig.Probe.Probed.physical
#print axioms Tig.Probe.Decoded.forget
#print axioms Tig.Probe.Parsed.walk
#print axioms Tig.Probe.Available.within
#print axioms Tig.Probe.Available.split
#print axioms Tig.Probe.Reads.available
#print axioms Tig.Probe.Parsed.available
#print axioms Tig.Probe.Decoded.available
#print axioms Tig.Probe.Decoded.root
#print axioms Tig.Probe.readable_root
#print axioms Tig.Lookup.Root.walk
#print axioms Tig.Lookup.Child.walk
#print axioms Tig.Lookup.Searched.walk
#print axioms Tig.Lookup.Looked.walk
#print axioms Tig.Lookup.root
#print axioms Tig.Lookup.searched
#print axioms Tig.Lookup.cat
#print axioms Tig.Lookup.Looked.success
#print axioms Tig.Contents.body
#print axioms Tig.Contents.identified
#print axioms Tig.Contents.resolved
#print axioms Tig.Contents.retained
#print axioms Tig.Contents.observed
#print axioms Tig.Contents.answered
#print axioms Tig.Payloads.staged
#print axioms Tig.Payloads.unpack
#print axioms Tig.Payloads.stored
#print axioms Tig.Payloads.last_value
#print axioms Tig.Payloads.edited
#print axioms Tig.Payloads.result
#print axioms Tig.Numbered.Access.extend_index
#print axioms Tig.Numbered.Access.grow_both
#print axioms Tig.Numbered.Access.retarget
#print axioms Tig.Numbered.Access.Targeted.walk
#print axioms Tig.Numbered.Access.target
#print axioms Tig.Numbered.Access.published_name
#print axioms Tig.Numbered.Access.root
#print axioms Tig.Numbered.Access.load
#print axioms Tig.Numbered.Access.cat
#print axioms Tig.Numbered.Renaming.Same.compare
#print axioms Tig.Numbered.Renaming.start
#print axioms Tig.Numbered.Renaming.decide_same
#print axioms Tig.Numbered.Renaming.views
#print axioms Tig.Numbered.Renaming.advance
#print axioms Tig.Numbered.Correspondence.align
#print axioms Tig.Numbered.Correspondence.complete
#print axioms Tig.Numbered.Correspondence.paired
#print axioms Tig.Numbered.Correspondence.matching
#print axioms Tig.Numbered.Correspondence.renamed
#print axioms Tig.Numbered.Correspondence.preserve
#print axioms Tig.Numbered.Correspondence.admits
#print axioms Tig.Numbered.Correspondence.actual
#print axioms Tig.Numbered.Correspondence.replay
#print axioms Tig.Choices.merge_labels
#print axioms Tig.Choices.overlapping
#print axioms Tig.Choices.independent
#print axioms Tig.Choices.disjoint
#print axioms Tig.Choices.executable
#print axioms Tig.Choices.side
#print axioms Tig.Choices.value
#print axioms Tig.Choices.identical
#print axioms Tig.Choices.keep
#print axioms Tig.Choices.take
#print axioms Tig.Choices.conflict
#print axioms Tig.Choices.conflict_iff
#print axioms Tig.Choices.plan_conflict
#print axioms Tig.Choices.conflicting_files
#print axioms Tig.Choices.impossible
#print axioms Tig.Choices.change
#print axioms Tig.Choices.resolved
#print axioms Tig.Numbered.RefReplay.accepts
#print axioms Tig.Numbered.RefReplay.guard_matches
#print axioms Tig.Numbered.RefReplay.stale
#print axioms Tig.Numbered.RefReplay.dirty
#print axioms Tig.Numbered.RefReplay.ref_labels
#print axioms Tig.Numbered.RefReplay.competition
#print axioms Tig.Numbered.RefReplay.occupied
#print axioms Tig.Numbered.RefReplay.immutable
#print axioms Tig.Numbered.RefReplay.commit
#print axioms Tig.Numbered.RefReplay.acknowledged
#print axioms Tig.Numbered.RefReplay.recovery
#print axioms Tig.Numbered.RefReplay.prefix_valid
#print axioms Tig.Numbered.RefReplay.crash
#print axioms Tig.Numbered.RefReplay.reject_gap
#print axioms Tig.Numbered.RefReplay.ancestry
#print axioms Tig.Numbered.RefReplay.legal_rows
#print axioms Tig.Numbered.RefReplay.refinement
#print axioms Tig.Numbered.RefReplay.retry
#print axioms Tig.Numbered.RefReplay.post_crash
#print axioms Tig.Numbered.WireIndex.empty_index
#print axioms Tig.Numbered.WireIndex.token_roundtrip
#print axioms Tig.Numbered.WireIndex.seeded_after
#print axioms Tig.Numbered.WireIndex.lift_rows
#print axioms Tig.Numbered.WireIndex.lift_aligned
#print axioms Tig.Numbered.WireIndex.ref_step
#print axioms Tig.Numbered.WireIndex.replay_head
#print axioms Tig.Numbered.WireIndex.tip_after
#print axioms Tig.Numbered.WireIndex.seal_agrees
#print axioms Tig.Numbered.WireIndex.occurs
#print axioms Tig.Numbered.WireIndex.replay_root
#print axioms Tig.Numbered.WireIndex.recorded_in
#print axioms Tig.Numbered.WireIndex.known_id
#print axioms Tig.Numbered.WireIndex.actual_head
#print axioms Tig.Numbered.WireIndex.after
#print axioms Tig.Numbered.WireReply.head_from_events
#print axioms Tig.Numbered.WireReply.spellings
#print axioms Tig.Numbered.WireReply.log_from_events
#print axioms Tig.Numbered.WireReply.last_view
#print axioms Tig.Numbered.WireReply.wire_view
#print axioms Tig.Numbered.WireReply.replies
#print axioms Tig.Numbered.WireCheck.expected_from_journal
#print axioms Tig.Numbered.WireCheck.expected_tip
#print axioms Tig.Numbered.WireCheck.precheck
#print axioms Tig.Numbered.WireCheck.stale_write
#print axioms Tig.Numbered.WireCheck.edit_check
#print axioms Tig.Numbered.WireCheck.prior_lookup
#print axioms Tig.Numbered.WireCheck.branch_check
#print axioms Tig.Numbered.WireFrame.ordered
#print axioms Tig.Numbered.WireFrame.consumed
#print axioms Tig.Numbered.WireFrame.coverage
#print axioms Tig.Numbered.WireFrame.fresh
#print axioms Tig.Numbered.WireFrame.OpenPrefix.tips
#print axioms Tig.Numbered.WireFrame.OpenPrefix.forward
#print axioms Tig.Numbered.WireFrame.replayed
#print axioms Tig.Numbered.WireFrame.open_prefix
#print axioms Tig.Numbered.WireFrame.actual
#print axioms Tig.Numbered.WireFrame.permitted
#print axioms Tig.Numbered.WireFrame.inspected
#print axioms Tig.Numbered.WireFrame.written_append
#print axioms Tig.Numbered.WireFrame.extend
#print axioms Tig.Numbered.WireFrame.prepared
#print axioms Tig.Numbered.WireFrame.genesis_decoded
#print axioms Tig.Numbered.WireFrame.genesis_read
#print axioms Tig.Numbered.WireMaps.refs_sorted
#print axioms Tig.Numbered.WireMaps.roots_sorted
#print axioms Tig.Numbered.WireMaps.inserted
#print axioms Tig.Numbered.WireMaps.roots_complete
#print axioms Tig.Numbered.WireMaps.refs_latest
#print axioms Tig.Numbered.WireMaps.view
#print axioms Tig.Numbered.WireMaps.is_target
#print axioms Tig.Numbered.WireMaps.branch_source
#print axioms Tig.Numbered.WireCache.cached_ids
#print axioms Tig.Numbered.WireCache.unique_ids
#print axioms Tig.Numbered.WireCache.cache_all
#print axioms Tig.Numbered.WireCache.cache_bound
#print axioms Tig.Numbered.WireCache.cache_source
#print axioms Tig.Numbered.WireCache.cache_objects
#print axioms Tig.Numbered.WireCache.backed
#print axioms Tig.Numbered.WireCache.replay_checked
#print axioms Tig.Numbered.WireCache.map_replay
#print axioms Tig.Numbered.WireCache.traverse
#print axioms Tig.Numbered.WireCache.attach
#print axioms Tig.Numbered.WireCache.numbered
#print axioms Tig.Numbered.WireCache.reconstructed
#print axioms Tig.Numbered.WireCache.published
#print axioms Tig.Numbered.WireCache.stored_parents
#print axioms Tig.Numbered.WireCache.dictionary
#print axioms Tig.Numbered.WireCache.bad
#print axioms Tig.Numbered.WireCache.suffix
#print axioms Tig.Numbered.WireCache.miss
#print axioms Tig.Numbered.WireCache.rejected
#print axioms Tig.Numbered.WireCache.load_failure
#print axioms Tig.Numbered.WireCache.cannot_refuse
#print axioms Tig.Numbered.WireCache.loaded
#print axioms Tig.Probe.check_start
#print axioms Tig.Probe.Children.append
#print axioms Tig.Probe.Children.advance
#print axioms Tig.Probe.checked_tag
#print axioms Tig.Probe.Children.edges
#print axioms Tig.Probe.bucket_step
#print axioms Tig.Probe.bucket_failed
#print axioms Tig.Probe.blob_failed
#print axioms Tig.Probe.Prefetched.append
#print axioms Tig.Probe.prefetch_step
#print axioms Tig.Probe.prefetch_failed
#print axioms Tig.Scan.Across.walk
#print axioms Tig.Scan.Across.done
#print axioms Tig.Scan.Across.failed
#print axioms Tig.Scan.Stopped.walk
#print axioms Tig.Scan.blob_visit
#print axioms Tig.Scan.blob_miss
#print axioms Tig.Scan.bucket_visit
#print axioms Tig.Scan.bucket_miss
#print axioms Tig.Scan.failed_blobs
#print axioms Tig.Scan.failed_slots
#print axioms Tig.Scan.requested
#print axioms Tig.Scan.failed_audit
#print axioms Tig.Scan.intact
#print axioms Tig.Scan.scanned
#print axioms Tig.Scan.answered
#print axioms Tig.Scan.recovery
#print axioms Tig.Numbered.WireMaps.name_ascii
#print axioms Tig.Numbered.WireMaps.lex
#print axioms Tig.Numbered.WireMaps.identical
#print axioms Tig.Numbered.WireMaps.name_of_hit
#print axioms Tig.Numbered.WireMaps.pairs
#print axioms Tig.Numbered.WireMaps.order
#print axioms Tig.Numbered.WireMaps.exact_bytes
#print axioms Tig.Numbered.WireMaps.answered_audit
#print axioms Tig.Numbered.WireMaps.spelled
#print axioms Tig.Numbered.WireMaps.maps
#print axioms Tig.TraceFailure.normal
#print axioms Tig.TraceFailure.delivered
#print axioms Tig.TraceFailure.probed
#print axioms Tig.TraceFailure.fetched
#print axioms Tig.TraceFailure.decoded
#print axioms Tig.TraceFailure.target
#print axioms Tig.TraceFailure.bucket
#print axioms Tig.TraceFailure.blob
#print axioms Tig.TraceFailure.root
#print axioms Tig.TraceFailure.search
#print axioms Tig.TraceFailure.lookup
#print axioms Tig.TraceFailure.slots
#print axioms Tig.TraceFailure.damaged
#print axioms Tig.TraceFailure.journal
#print axioms Tig.TraceFailure.opening
#print axioms Tig.TraceFailure.recover
#print axioms Tig.TraceFailure.attached
#print axioms Tig.TraceFailure.attach_failure
#print axioms Tig.TraceFailure.unpublished_cat
#print axioms Tig.Listing.Checked.walk
#print axioms Tig.Listing.Checked.done
#print axioms Tig.Listing.Checked.failed
#print axioms Tig.Listing.listed
#print axioms Tig.Listing.failed
#print axioms Tig.Listing.Failed.walk
#print axioms Tig.Listing.broken
#print axioms Tig.Listing.ordinary
#print axioms Tig.Listing.inputs
#print axioms Tig.Listing.merge_inputs
#print axioms Tig.Listing.Checked.pairs
#print axioms Tig.Listing.Checked.stable
#print axioms Tig.Listing.Manifest.inspected
#print axioms Tig.Listing.exact_listing
#print axioms Tig.Listing.Manifest.exact
#print axioms Tig.Listing.unique_tag
#print axioms Tig.Listing.placement
#print axioms Tig.Listing.start
#print axioms Tig.Listing.consume
#print axioms Tig.Listing.add
#print axioms Tig.Listing.scan
#print axioms Tig.Listing.same_result
#print axioms Tig.MergeImages.planned
#print axioms Tig.MergeImages.decided
#print axioms Tig.MergeImages.installed
#print axioms Tig.MergeImages.payloads
#print axioms Tig.MergeImages.complete
#print axioms Tig.Listing.Manifest.walk
#print axioms Tig.Listing.walks
#print axioms Tig.Numbered.WireSeals.extend
#print axioms Tig.Numbered.WireSeals.chain
#print axioms Tig.Numbered.WireSeals.recognized
#print axioms Tig.Numbered.WireSeals.rows_sealed
#print axioms Tig.Numbered.WireSeals.digests
#print axioms Tig.Numbered.WireSeals.published
#print axioms Tig.Numbered.Slots.returns
#print axioms Tig.Numbered.Slots.rejected
#print axioms Tig.Numbered.Slots.canonical_tag
#print axioms Tig.Numbered.Slots.executable
#print axioms Tig.Numbered.Slots.packed
#print axioms Tig.Planning.refused
#print axioms Tig.Planning.failed_blob
#print axioms Tig.Planning.failed_bucket
#print axioms Tig.Planning.failed_input
#print axioms Tig.Planning.submission
#print axioms Tig.Planning.preparation
#print axioms Tig.Planning.Candidate.produced
#print axioms Tig.Planning.Candidate.walk
#print axioms Tig.Planning.split_edit
#print axioms Tig.Planning.refusal
#print axioms Tig.Planning.edit
#print axioms Tig.Planning.number
#print axioms Tig.Planning.initial
#print axioms Tig.Planning.blobs
#print axioms Tig.Planning.bucket_bytes
#print axioms Tig.Planning.valid_slots
#print axioms Tig.Planning.numbered
#print axioms Tig.Planning.buckets
#print axioms Tig.Planning.Candidate.named
#print axioms Tig.Planning.append_saved
#print axioms Tig.Planning.bucket_step
#print axioms Tig.Planning.blob_step
#print axioms Tig.Probe.ObjectWalk.walk
#print axioms Tig.Probe.ObjectWalk.join
#print axioms Tig.Probe.Probed.objects
#print axioms Tig.Probe.Decoded.objects
#print axioms Tig.Probe.Active.prepend
#print axioms Tig.Probe.ObjectWalk.pending
#print axioms Tig.Probe.Objects.done
#print axioms Tig.Probe.Objects.fail
#print axioms Tig.Probe.Objects.lift
#print axioms Tig.Probe.Objects.bind
#print axioms Tig.Probe.Objects.pointed
#print axioms Tig.Probe.Objects.pending
#print axioms Tig.Probe.Objects.transfer
#print axioms Tig.Probe.Objects.fold
#print axioms Tig.Probe.Objects.mapM
#print axioms Tig.Probe.Objects.snapshot
#print axioms Tig.Probe.Objects.root
#print axioms Tig.Probe.Objects.bucket
#print axioms Tig.Probe.Objects.blob
#print axioms Tig.Probe.Objects.children
#print axioms Tig.Probe.Objects.check
#print axioms Tig.Probe.Objects.entries
#print axioms Tig.Probe.Objects.data
#print axioms Tig.Probe.Objects.group
#print axioms Tig.Probe.Objects.audit
#print axioms Tig.Probe.Pointed.actual
#print axioms Tig.Probe.Pointed.active
#print axioms Tig.Probe.Pointed.failed
#print axioms Tig.Probe.Pointed.pure_result
#print axioms Tig.Probe.Pointed.split
#print axioms Tig.Probe.Pointed.during_bind
#print axioms Tig.Probe.Pointed.loading
#print axioms Tig.Probe.Pointed.search
#print axioms Tig.Probe.Pointed.cat
#print axioms Tig.Probe.Objects.stage
#print axioms Tig.Probe.Objects.patch_stage
#print axioms Tig.Probe.Objects.fetching
#print axioms Tig.Probe.Objects.prefetching
#print axioms Tig.Probe.Objects.save
#print axioms Tig.Probe.Objects.edges
#print axioms Tig.Probe.Objects.review
#print axioms Tig.Probe.Objects.edit
#print axioms Tig.Probe.Objects.expect
#print axioms Tig.Probe.Objects.patch
#print axioms Tig.Probe.Objects.merging
#print axioms Tig.Probe.Pointed.patch
#print axioms Tig.Probe.Pointed.merge_preflight
#print axioms Tig.Probe.Pointed.merge
#print axioms Tig.Numbered.WireCache.Cached.lift
#print axioms Tig.Numbered.WireCache.From.progress
#print axioms Tig.Numbered.WireCache.From.lift
#print axioms Tig.Numbered.WireCache.blank
#print axioms Tig.Numbered.WireCache.Progress.start
#print axioms Tig.Numbered.WireCache.Progress.lift
#print axioms Tig.Numbered.WireCache.Progress.hit
#print axioms Tig.Numbered.WireCache.Progress.read
#print axioms Tig.Numbered.WireCache.Progress.failed
#print axioms Tig.Numbered.WireCache.Progress.finish
#print axioms Tig.Numbered.WireCache.stopped
#print axioms Tig.Numbered.WireCache.Bad.denied
#print axioms Tig.Numbered.WireCache.denied
#print axioms Tig.Numbered.WireCache.accepted
#print axioms Tig.Numbered.WireCache.wire_next
#print axioms Tig.GraphEdit.still_published
#print axioms Tig.GraphEdit.previous
#print axioms Tig.GraphEdit.listed
#print axioms Tig.GraphEdit.keep_pair
#print axioms Tig.GraphEdit.references
#print axioms Tig.GraphEdit.publication
#print axioms Tig.GraphEdit.installed
#print axioms Tig.Numbered.Ancestry.Path.nonzero
#print axioms Tig.Numbered.Ancestry.Path.trans
#print axioms Tig.Numbered.Ancestry.positive
#print axioms Tig.Numbered.Ancestry.retain
#print axioms Tig.Numbered.Ancestry.prior_target
#print axioms Tig.Numbered.Ancestry.older
#print axioms Tig.Numbered.Ancestry.earlier
#print axioms Tig.Numbered.Ancestry.added
#print axioms Tig.Numbered.Ancestry.sound
#print axioms Tig.Numbered.Ancestry.reached
#print axioms Tig.Numbered.Ancestry.scan
#print axioms Tig.Numbered.Ancestry.exposed
#print axioms Tig.Numbered.Ancestry.parents_exact
#print axioms Tig.Numbered.Ancestry.same_walk
#print axioms Tig.Numbered.Ancestry.actual
#print axioms Tig.Numbered.Ancestry.selection
#print axioms Tig.Numbered.Ancestry.rejected_zero
#print axioms Tig.Numbered.Ancestry.picked
#print axioms Tig.Numbered.Ancestry.unseen
#print axioms Tig.Numbered.Ancestry.operands
#print axioms Tig.Numbered.Ancestry.below_iff
#print axioms Tig.Numbered.Ancestry.common_iff
#print axioms Tig.Numbered.Ancestry.candidate
#print axioms Tig.Numbered.Ancestry.exact_base
#print axioms Tig.Numbered.Ancestry.refused
#print axioms Tig.Numbered.Ancestry.related
#print axioms Tig.Numbered.Ancestry.audited
#print axioms Tig.Numbered.Ancestry.visible
#print axioms Tig.Numbered.Ancestry.named
#print axioms Tig.Numbered.Ancestry.complete_walk
#print axioms Tig.Numbered.Ancestry.common_actual
#print axioms Tig.Numbered.Ancestry.frontier_actual
#print axioms Tig.Numbered.Ancestry.succeeds
#print axioms Tig.Numbered.Ancestry.same_base
#print axioms Tig.Numbered.Ancestry.cached
#print axioms Tig.Numbered.Ancestry.conflict
#print axioms Tig.Numbered.Ancestry.spelled
#print axioms Tig.Numbered.MergeSource.published_as
#print axioms Tig.Numbered.MergeSource.unchanged
#print axioms Tig.Numbered.MergeSource.selected
#print axioms Tig.Numbered.MergeSource.plan_inputs
#print axioms Tig.Numbered.MergeSource.preflight
#print axioms Tig.Numbered.MergeSource.opened_inputs
#print axioms Tig.TwoPass.saved
#print axioms Tig.TwoPass.step
#print axioms Tig.TwoPass.collected
#print axioms Tig.TwoPass.stopped
#print axioms Tig.TwoPass.missing
#print axioms Tig.TwoPass.resolved
#print axioms Tig.TwoPass.same_order
#print axioms Tig.TwoPass.executable
#print axioms Tig.Revision.address_size
#print axioms Tig.Revision.route
#print axioms Tig.Revision.distribute
#print axioms Tig.Revision.applied_at
#print axioms Tig.Revision.replace
#print axioms Tig.Revision.absent
#print axioms Tig.Revision.present
#print axioms Tig.Revision.replaced
#print axioms Tig.Revision.untouched
#print axioms Tig.Revision.retained
#print axioms Tig.Revision.root_lookup
#print axioms Tig.Revision.revised
#print axioms Tig.BuildOrder.expected_sorted
#print axioms Tig.BuildOrder.patch_step
#print axioms Tig.BuildOrder.compiled
#print axioms Tig.BuildOrder.parsed
#print axioms Tig.BuildOrder.outputs
#print axioms Tig.BuildOrder.staged
#print axioms Tig.BuildOrder.build_step
#print axioms Tig.BuildOrder.invalid
#print axioms Tig.BuildOrder.expect
#print axioms Tig.BuildOrder.bad_patch
#print axioms Tig.StoreInput.same
#print axioms Tig.StoreInput.spelling
#print axioms Tig.StoreInput.verify
#print axioms Tig.StoreInput.reuse
#print axioms Tig.StoreInput.intern
#print axioms Tig.StoreInput.outside
#print axioms Tig.StoreInput.roundtrip
#print axioms Tig.StoreInput.path
#print axioms Tig.StoreInput.read
#print axioms Tig.StoreInput.staging
#print axioms Tig.StoreInput.prepared
#print axioms Tig.Script.At.continueWith
#print axioms Tig.DirectoryInput.locate
#print axioms Tig.DirectoryInput.closing
#print axioms Tig.Transfer.Received.initial
#print axioms Tig.Transfer.Received.sizes
#print axioms Tig.Transfer.Received.read
#print axioms Tig.Transfer.Received.retry
#print axioms Tig.Transfer.Received.pending
#print axioms Tig.Transfer.Received.returned
#print axioms Tig.Transfer.Between.extend
#print axioms Tig.Emitted.pending
#print axioms Tig.Emitted.checksum
#print axioms Tig.Emitted.help
#print axioms Tig.Emitted.sent
#print axioms Tig.Emitted.emitted
#print axioms Tig.Step.Completed.join
#print axioms Tig.Step.Replacement.flush
#print axioms Tig.Step.Replacement.ready
#print axioms Tig.Step.Replacement.staged
#print axioms Tig.Step.Replacement.installed
#print axioms Tig.OrderedInstall.objects
#print axioms Tig.OrderedInstall.initial
#print axioms Tig.OrderedInstall.advance
#print axioms Tig.OrderedInstall.visible
#print axioms Tig.OrderedInstall.publish
#print axioms Tig.OrderedInstall.persist
#print axioms Tig.OrderedInstall.receipt
#print axioms Tig.Script.At.split
#print axioms Tig.DispatchIO.executed
#print axioms Tig.DispatchIO.reporting
#print axioms Tig.DispatchIO.ready
#print axioms Tig.DispatchIO.accepted
#print axioms Tig.DispatchIO.success
#print axioms Tig.RootClaim.checked
#print axioms Tig.RootClaim.error_origin
#print axioms Tig.RootClaim.returns
#print axioms Tig.CompilerCheck.approved
#print axioms Tig.CompilerCheck.no_panic_symbol
#print axioms Tig.Existing.split
#print axioms Tig.Existing.success
#print axioms Tig.Existing.replies
#print axioms Tig.Existing.head
#print axioms Tig.Existing.log
#print axioms Tig.Existing.listed
#print axioms Tig.Existing.known
#print axioms Tig.Existing.cat_case
#print axioms Tig.Existing.list_case
#print axioms Tig.Existing.cat
#print axioms Tig.Existing.readback
#print axioms Tig.Existing.list
#print axioms Tig.Numbered.ReviewFields.checked
#print axioms Tig.Numbered.ReviewFields.extend
#print axioms Tig.Numbered.ReviewFields.form
#print axioms Tig.Numbered.ReviewFields.numbered
#print axioms Tig.Numbered.Publication.decision
#print axioms Tig.Numbered.Publication.approved
#print axioms Tig.Numbered.Publication.recording
#print axioms Tig.Numbered.Publication.returned
#print axioms Tig.Numbered.Publication.order
#print axioms Tig.Writing.planned
#print axioms Tig.Writing.completed
#print axioms Tig.Writing.active
#print axioms Tig.GenesisOrder.prepared
#print axioms Tig.GenesisOrder.pending
#print axioms Tig.GenesisOrder.recording
#print axioms Tig.GenesisOrder.returned
#print axioms Tig.GenesisOrder.order
#print axioms Tig.BranchDecision.exact_code
#print axioms Tig.BranchDecision.rejected
#print axioms Tig.BranchDecision.stage
#print axioms Tig.BranchDecision.taken
#print axioms Tig.Script.Runs.followed
#print axioms Tig.Existing.returned
#print axioms Tig.BranchDecision.cli
#print axioms Tig.BranchDecision.seen_live
#print axioms Tig.BranchDecision.after
#print axioms Tig.BranchDecision.dispatch
#print axioms Tig.Numbered.WireCache.occurs_iff
#print axioms Tig.Numbered.WireCache.projected_roots
#print axioms Tig.Numbered.WireCache.reconstructed_index
#print axioms Tig.Existing.verify
#print axioms Tig.Existing.cli_recover
#print axioms Tig.ReaderContract.exact_field
#print axioms Tig.ReaderContract.smaller
#print axioms Tig.ReaderContract.reader
#print axioms Tig.ReaderContract.slot_pair
#print axioms Tig.ReaderContract.width
#print axioms Tig.Encoding.spelling
#print axioms Tig.Encoding.consumed
#print axioms Tig.Encoding.canonical
#print axioms Tig.Encoding.invalid
#print axioms Tig.Patch.Spec.parser_steps
#print axioms Tig.Patch.Spec.unit_size
#print axioms Tig.Patch.Spec.decoded
#print axioms Tig.Patch.Spec.scalar_size
#print axioms Tig.Patch.Spec.scalar_value
#print axioms Tig.Patch.Spec.unicode
#print axioms Tig.Packed.absorb_block
#print axioms Tig.Packed.initial_budget
#print axioms Tig.Packed.budget_preserved
#print axioms Tig.Packed.exhausted
#print axioms Tig.SHA.Schedule.advance
#print axioms Tig.SHA.Schedule.word_init
#print axioms Tig.SHA.Schedule.offset_init
#print axioms Tig.SHA.Schedule.step_init
#print axioms Tig.SHA.Schedule.seed_length
#print axioms Tig.SHA.Schedule.width
#print axioms Tig.SHA.Schedule.word_preserved
#print axioms Tig.SHA.Schedule.offset_preserved
#print axioms Tig.SHA.Schedule.step_preserved
#print axioms Tig.SHA.Schedule.stable
#print axioms Tig.SHA.Schedule.initial_word
#print axioms Tig.SHA.Schedule.expanded_word
#print axioms Tig.SHA.Schedule.executable
#print axioms Tig.SHA.Schedule.block
#print axioms Tig.EditDecision.order
#print axioms Tig.EditDecision.authorized
#print axioms Tig.EditDecision.ready
#print axioms Tig.EditDecision.decide_edit
#print axioms Tig.EditDecision.approved_edit
#print axioms Tig.EditDecision.returned
#print axioms Tig.EditDecision.active
#print axioms Tig.PatchDecision.order
#print axioms Tig.PatchDecision.passed
#print axioms Tig.PatchDecision.staged
#print axioms Tig.PatchDecision.planned
#print axioms Tig.PatchDecision.approved
#print axioms Tig.PatchDecision.returned
#print axioms Tig.PatchDecision.active
#print axioms Tig.MergeDecision.order
#print axioms Tig.MergeDecision.source
#print axioms Tig.MergeDecision.planned
#print axioms Tig.MergeDecision.approved
#print axioms Tig.MergeDecision.returned
#print axioms Tig.MergeDecision.active
#print axioms Tig.Visibility.failed
#print axioms Tig.Visibility.stopped
#print axioms Tig.Visibility.interrupted
#print axioms Tig.Visibility.attempt
#print axioms Tig.Visibility.Honors.exact_image
#print axioms Tig.Visibility.unchanged
#print axioms Tig.Tx.Prepared.shows
#print axioms Tig.Tx.branching
#print axioms Tig.Tx.from_open
#print axioms Tig.Tx.creating
#print axioms Tig.Tx.attach
#print axioms Tig.Tx.built
#print axioms Tig.Tx.replayed
#print axioms Tig.Tx.record
#print axioms Tig.Tx.continue_history
#print axioms Tig.Tx.initial
#print axioms Tig.Tx.visible
#print axioms Tig.Tx.pending
#print axioms Tig.Tx.finished
#print axioms Tig.Tx.authorized_effect
#print axioms Tig.Tx.returned
#print axioms Tig.Tx.derive
#print axioms Tig.Tx.submitted
#print axioms Tig.Tx.prepend
#print axioms Tig.Tx.initialized
#print axioms Tig.Tx.branch
#print axioms Tig.Tx.edited
#print axioms Tig.Tx.edit_call
#print axioms Tig.Tx.patched
#print axioms Tig.Tx.merged
#print axioms Tig.Tx.committing
#print axioms Tig.Tx.readback
#print axioms Tig.Tx.visible_patch
#print axioms Tig.Tx.visible_merge
#print axioms Tig.Tx.conclude
#print axioms Tig.Tx.opened
#print axioms Tig.Tx.dispatched
#print axioms Tig.Tx.started
#print axioms Tig.Tx.locked
#print axioms Tig.Tx.ran
#print axioms Tig.Tx.cli_write
#print axioms Tig.Tx.loading
#print axioms Tig.Tx.while_locked
#print axioms Tig.Tx.cli_writing
#print axioms Tig.Power.first_sync
#print axioms Tig.Power.publication
#print axioms Tig.Power.classify
#print axioms Tig.Power.transition
#print axioms Tig.Power.both
#print axioms Tig.Power.visited
#print axioms Tig.Power.replayed
#print axioms Tig.Power.continue_call
#print axioms Tig.Power.pending_step
#print axioms Tig.Power.returned_step
#print axioms Tig.Power.certificate
#print axioms Tig.Power.transfer
#print axioms Tig.Power.extend_view
#print axioms Tig.Power.continued
#print axioms Tig.Power.available
#print axioms Tig.Power.retained
#print axioms Tig.Power.input
#print axioms Tig.Power.grounded
#print axioms Tig.Power.visible_restart
#print axioms Tig.Power.future
#print axioms Tig.Power.acknowledged
#print axioms Tig.Power.cli_durable
#print axioms Tig.Power.no_bad
#print axioms Tig.Power.cannot_refuse
#print axioms Tig.Power.stale_call
#print axioms Tig.Power.stale_replay
#print axioms Tig.Power.cli_stale_after
#print axioms Tig.Power.queried
#print axioms Tig.Power.query_reopen
#print axioms Tig.Power.cli_reopen
#print axioms Tig.Power.cli_head_reopen
#print axioms Tig.Power.cli_log_reopen
#print axioms Tig.Power.listed_iff
#print axioms Tig.Power.cli_cat_reopen
#print axioms Tig.Power.cli_list_reopen
#print axioms Tig.Power.file_reply
#print axioms Tig.Power.cli_cat_after
#print axioms Tig.Preflight.invalid
#print axioms Tig.Preflight.decision_at
#print axioms Tig.Preflight.conflict_after
#print axioms Tig.Preflight.consecutive
#print axioms Tig.Preflight.init_check
#print axioms Tig.Preflight.init_code
#print axioms Tig.Preflight.recorded
#print axioms Tig.Preflight.init_stage
#print axioms Tig.Preflight.cli_init_stage
#print axioms Tig.Preflight.stored_conflict
#print axioms Tig.Preflight.current
#print axioms Tig.Preflight.unselectable
#print axioms Tig.Preflight.intact_inputs
#print axioms Tig.Preflight.edit_check
#print axioms Tig.Preflight.edit_rejection
#print axioms Tig.Preflight.edit_code
#print axioms Tig.Preflight.checked
#print axioms Tig.Preflight.parse_error
#print axioms Tig.Preflight.patch_stage
#print axioms Tig.Preflight.merge_stage
#print axioms Tig.Preflight.audit_reply
#print axioms Tig.Preflight.checks
#print axioms Tig.Preflight.returned
#print axioms Tig.Preflight.cli_preflight
#print axioms Tig.Preflight.Special.error
#print axioms Tig.Preflight.recording_ordinary
#print axioms Tig.Preflight.Special.not_recorded
#print axioms Tig.Preflight.Special.changed
#print axioms Tig.Preflight.special_dispatch
#print axioms Tig.Preflight.no_init_conflict
#print axioms Tig.Preflight.special_execution
#print axioms Tig.Preflight.cli_conflict
#print axioms Tig.Termination.read_failure
#print axioms Tig.Termination.write_failure
#print axioms Tig.Termination.stdout
#print axioms Tig.Termination.checksum
#print axioms Tig.Termination.repository
#print axioms Tig.Termination.cli_outcome
#print axioms Tig.Termination.tail_at
#print axioms Tig.Termination.invocation
#print axioms Tig.Termination.argv_outcome
#print axioms Tig.Tx.fixed_approval
#print axioms Tig.Tx.candidates_kept
#print axioms Tig.Tx.Fixed.written
#print axioms Tig.Tx.Fixed.recover
#print axioms Tig.Tx.Fixed.target
#print axioms Tig.Tx.Fixed.apply
#print axioms Tig.Tx.edit_trials
#print axioms Tig.Tx.OrderedTrials.approve
#print axioms Tig.Tx.Fixed.project
#print axioms Tig.Tx.installed_overlay
#print axioms Tig.Tx.applied_edit
#print axioms Tig.Tx.receipt
#print axioms Tig.Tx.Receipt.objects
#print axioms Tig.Tx.opened_receipt
#print axioms Tig.Tx.success
#print axioms Tig.Tx.stored_at
#print axioms Tig.Tx.submitted_at
#print axioms Tig.Tx.material_bytes
#print axioms Tig.Tx.issued_edit
#print axioms Tig.Tx.updated
#print axioms Tig.Tx.cli_patch
#print axioms Tig.Tx.cli_snapshot
#print axioms Tig.Tx.cli_edit
#print axioms Tig.Tx.merged_at
#print axioms Tig.Tx.cli_merge
#print axioms Tig.Tx.Fixed.apply_at
#print axioms Tig.Tx.shared_at
#print axioms Tig.Tx.cli_branch
#print axioms Tig.Tx.created_at
#print axioms Tig.Tx.cli_init
#print axioms Tig.IRSafety.checked_site
#print axioms Tig.IRSafety.in_bounds
#print axioms Tig.IRSafety.safe
#print axioms Tig.IRSafety.certified
#print axioms Tig.IRSafety.main_safe
#print axioms Tig.RootClaim.split
#print axioms Tig.RootClaim.join
#print axioms Tig.RootClaim.finish
#print axioms Tig.RootClaim.at_request
#print axioms Tig.RootClaim.io_equal
#print axioms Tig.EntryClaim.no_panic_flag
#print axioms Tig.EntryClaim.exit_clause
#print axioms Tig.EntryClaim.checked
#print axioms Tig.EntryClaim.starts
#print axioms Tig.EntryClaim.sound
#print axioms Tig.EntryClaim.keeps
#print axioms Tig.Tx.branch_absent
#print axioms Tig.Tx.Receipt.output
#print axioms Tig.Tx.Success.output
#print axioms Tig.main_calls
#print axioms Tig.Script.returned
#print axioms Tig.Script.failed
#print axioms Tig.main_error
#print axioms Tig.main_exit
#print axioms Tig.main_prefix
#print axioms Tig.Numbered.Storage.retained
#print axioms Tig.Numbered.Storage.restarted
#print axioms Tig.Numbered.Storage.permanent
#print axioms Tig.Numbered.Storage.recorded
#print axioms Tig.Numbered.Storage.Changes.exact
#print axioms Tig.Numbered.Storage.Changes.covered
#print axioms Tig.Numbered.Storage.occupied
#print axioms Tig.Numbered.Storage.projected
#print axioms Tig.Numbered.Storage.numbered
#print axioms Tig.Numbered.Storage.stopped
#print axioms Tig.Numbered.Storage.receipt
#print axioms Tig.Numbered.Storage.injective
#print axioms Tig.Numbered.Storage.preserves
#print axioms Tig.Numbered.Storage.lookup
#print axioms Tig.Numbered.Storage.decision_exact
#print axioms Tig.Numbered.Storage.tracked
#print axioms Tig.Numbered.Storage.installed
#print axioms Tig.Numbered.Storage.root_row
#print axioms Tig.Numbered.Dictionary.slot_number
#print axioms Tig.Numbered.Dictionary.Source.info
#print axioms Tig.Numbered.Dictionary.Leaf.info
#print axioms Tig.Numbered.Dictionary.Branch.info
#print axioms Tig.Numbered.Dictionary.Root.info
#print axioms Tig.Numbered.Dictionary.Leaf.valid
#print axioms Tig.Numbered.Dictionary.Branch.valid
#print axioms Tig.Numbered.Dictionary.Root.valid
#print axioms Tig.Numbered.Dictionary.Named.assigned
#print axioms Tig.Numbered.Dictionary.Source.read
#print axioms Tig.Numbered.Dictionary.published_iff
#print axioms Tig.Numbered.Dictionary.recovered_graph
#print axioms Tig.Numbered.Dictionary.unique_token
#print axioms Tig.Numbered.Dictionary.bounded
#print axioms Tig.Numbered.Dictionary.interned
#print axioms Tig.Numbered.Dictionary.initial_seeded
#print axioms Tig.Numbered.Dictionary.index
#print axioms Tig.Numbered.Dictionary.extended
#print axioms Tig.Numbered.Dictionary.assigned
#print axioms Tig.Numbered.Dictionary.entries_kept
#print axioms Tig.Numbered.Dictionary.opened
#print axioms Tig.Numbered.latest_exact
#print axioms Tig.Numbered.published_exact
#print axioms Tig.Numbered.parentage_exact
#print axioms Tig.Numbered.decision_exact
#print axioms Tig.Numbered.verdict
#print axioms Tig.Numbered.audit_exact
#print axioms Tig.Numbered.renamed
#print axioms Tig.Numbered.proposal
#print axioms Tig.Numbered.exampleIndex
#print axioms Tig.Transfer.Between.buffered
#print axioms Tig.Transfer.Between.remaining
#print axioms Tig.Exited.input_progress
#print axioms Tig.Exited.output_progress
#print axioms Tig.compiled_pack
#print axioms Tig.compiled_unpack
#print axioms Tig.main_wiring
#print axioms Tig.argv_outcome
#print axioms Tig.main_checked
#print axioms Tig.argv_cut
#print axioms Tig.main_executing
#print axioms Tig.failed_reservation
#print axioms Tig.failed_patch
#print axioms Tig.failed_scan
#print axioms Tig.failed_edit
#print axioms Tig.patch_stage
#print axioms Tig.merge_stage
#print axioms Tig.failed_build
#print axioms Tig.Packed.compiled_load
#print axioms Tig.Packed.logAt_exact
#print axioms Tig.Packed.append_exact
#print axioms Tig.Proposal.compiled_bytes
#print axioms Tig.Proposal.compiled_install
#print axioms Tig.Request.payload_exact
#print axioms Tig.Step.packed_program
#print axioms Tig.Packed.compiled_open
#print axioms Tig.Prepared.consequence
#print axioms Tig.visible_restart
#print axioms Tig.Packed.compiled_snapshot
#print axioms Tig.Packed.compiled_seal
#print axioms Tig.Packed.compiled_log
#print axioms Tig.Packed.compiled_hex
#print axioms Tig.Packed.compiled_child
#print axioms Tig.Packed.bucketAt_exact
#print axioms Tig.listing_closed
#print axioms Tig.stored_conflict
#print axioms Tig.merge_compared
#print axioms Tig.refinement
#print axioms Tig.replay_checked
#print axioms Tig.post_crash
#print axioms Tig.Script.read_stream
#print axioms Tig.Script.write_stream
#print axioms Tig.Transfer.received
#print axioms Tig.Transfer.sent
#print axioms Tig.Packed.compiled_text
#print axioms Tig.FileSessions.next_open
#print axioms Tig.FileSessions.writer
#print axioms Tig.Packed.root_exact
#print axioms Tig.Packed.compiled_rows
#print axioms Tig.Packed.block_exact
#print axioms Tig.Packed.cached_exact
#print axioms Tig.Packed.rootAddress_exact
#print axioms Tig.Packed.print_exact
#print axioms Tig.Packed.digest_exact
#print axioms Tig.Packed.address_exact
#print axioms Tig.Packed.compiled_address
#print axioms Tig.Packed.compiled_list
#print axioms Tig.Packed.compiled_slot
#print axioms Tig.Packed.decode_exact
#print axioms Tig.Packed.matched
#print axioms Tig.Renames.partial_objects
#print axioms Tig.Renames.installed_objects
#print axioms Tig.Renames.receipt_objects
#print axioms Tig.rebuilt_last
#print axioms Tig.assembled
#print axioms Tig.first_bad
#print axioms Tig.failed_attach
#print axioms Tig.load_failure
#print axioms Tig.Audit.failed_slots
#print axioms Tig.failed_audit
#print axioms Tig.recovery_failure
#print axioms Tig.fork_conflict_iff
#print axioms Tig.branch_after
#print axioms Tig.labels_valid
#print axioms Tig.codec_ok
#print axioms Tig.cli_codec
#print axioms Tig.overlong_rejected
#print axioms Tig.overrun_rejected
#print axioms Tig.slot_valid
#print axioms Tig.wrong_shapes
#print axioms Tig.strict_prefixes
#print axioms Tig.out_of_order
#print axioms Tig.sample_bucket
#print axioms Tig.sample_root
#print axioms Tig.decoded_utf8
#print axioms Tig.utf8_injective
#print axioms Tig.short_strings
#print axioms Tig.names_consistent
#print axioms Tig.Prepared.certified
#print axioms Tig.Encoding.ofBytes
#print axioms Tig.Encoding.overlong
#print axioms Tig.Encoding.character
#print axioms Tig.ordered_pairs
#print axioms Tig.listing_shape
#print axioms Tig.unique_exact
#print axioms Tig.refs_sorted
#print axioms Tig.refs_latest
#print axioms Tig.recover_latest
#print axioms Tig.Operational.command
#print axioms Tig.Step.ordinary
#print axioms Tig.Finished.usage
#print axioms Tig.Command.usage
#print axioms Tig.invalid_command
#print axioms Tig.startup
#print axioms Tig.program_codes
#print axioms Tig.program_conflict
#print axioms Tig.program_cut
#print axioms Tig.patch_cause
#print axioms Tig.merge_cause
#print axioms Tig.Command.cause
#print axioms Tig.Command.conflict_cause
#print axioms Tig.prepare_refused
#print axioms Tig.init_uncontested
#print axioms Tig.fork_refused
#print axioms Tig.edit_refused
#print axioms Tig.Routine.openStore
#print axioms Tig.Routine.queries
#print axioms Tig.Routine.stageBytes
#print axioms Tig.Routine.audit
#print axioms Tig.Ordinary.parse
#print axioms Tig.Ordinary.journal
#print axioms Tig.Ordinary.bucket
#print axioms Tig.Ordinary.snapshot
#print axioms Tig.Ordinary.reserveFileErrors
#print axioms Tig.Ordinary.rebuildErrors
#print axioms Tig.patch_error
#print axioms Tig.command_refuses
#print axioms Tig.wrong_guard_refused
#print axioms Tig.Ready.stale_commands
#print axioms Tig.Probe.failed_probe
#print axioms Tig.Probe.attempted
#print axioms Tig.Probe.Missing.ordinary
#print axioms Tig.AtInstall.steps
#print axioms Tig.Command.interrupted
#print axioms Tig.Script.Partial.bind_cases
#print axioms Tig.Script.Partial.extension
#print axioms Tig.Probe.partial_reads
#print axioms Tig.partial_install
#print axioms Tig.transact_cut
#print axioms Tig.Prepared.cut
#print axioms Tig.decoded_fits
#print axioms Tig.truncated
#print axioms Tig.trailing
#print axioms Tig.unordered
#print axioms Tig.missing_first
#print axioms Tig.later_answer
#print axioms Tig.Ready.previous
#print axioms Tig.merge_readback
#print axioms Tig.patch_readback
#print axioms Tig.command_reports
#print axioms Tig.reports_cat
#print axioms Tig.reports_recover
#print axioms Tig.reports_refs
#print axioms Tig.reports_unpublished
#print axioms Tig.reports_complete_list
#print axioms Tig.finish_cases
#print axioms Tig.Command.finished
#print axioms Tig.Delivered.one
#print axioms Tig.Delivered.two
#print axioms Tig.Command.produced
#print axioms Tig.Command.response
#print axioms Tig.Prepared.certificate
#print axioms Tig.Command.dispatch_exact
#print axioms Tig.Command.complete
#print axioms Tig.Command.supplied
#print axioms Tig.Command.completed
#print axioms Tig.Command.rejected
#print axioms Tig.access_exit
#print axioms Tig.Denied.reason
#print axioms Tig.Denied.safe
#print axioms Tig.access
#print axioms Tig.repository_success
#print axioms Tig.repository_conflict
#print axioms Tig.wrong_edit
#print axioms Tig.wrong_merge
#print axioms Tig.wrong_guard
#print axioms Tig.guard_syntax
#print axioms Tig.Runs.framed_prefix
#print axioms Tig.after_receipt
#print axioms Tig.moved_head
#print axioms Tig.Ready.stale_plans
#print axioms Tig.refused_cli
#print axioms Tig.Script.Runs.front
#print axioms Tig.Step.in_flight
#print axioms Tig.Ready.in_flight
#print axioms Tig.visible_image
#print axioms Tig.uncertain_visible
#print axioms Tig.decoded_parents
#print axioms Tig.parents_earlier
#print axioms Tig.opened_walk
#print axioms Tig.base_exact
#print axioms Tig.base_refused
#print axioms Tig.plan_keys
#print axioms Tig.ValueAt.compare
#print axioms Tig.merge_queries
#print axioms Tig.dispatch_merge
#print axioms Tig.dispatch_required
#print axioms Tig.merge_after_restart
#print axioms Tig.listing_exact
#print axioms Tig.listing_lookup
#print axioms Tig.listed_payload
#print axioms Tig.TreeBacked.value
#print axioms Tig.patch_retains
#print axioms Tig.Ready.reopened
#print axioms Tig.EditCommand.every_path
#print axioms Tig.rebuilt_retains
#print axioms Tig.edit_retains
#print axioms Tig.EditCommand.dispatch_put
#print axioms Tig.EditCommand.dispatch_rm
#print axioms Tig.EditCommand.dispatch_snapshot
#print axioms Tig.EditCommand.readback
#print axioms Tig.Located.query
#print axioms Tig.patch_query
#print axioms Tig.patch_after_restart
#print axioms Tig.fold_effect
#print axioms Tig.edit_effect
#print axioms Tig.staged_values
#print axioms Tig.rebuilt_values
#print axioms Tig.decoded_rows
#print axioms Tig.encode_valid
#print axioms Tig.Ready.row_valid
#print axioms Tig.Ready.admitted
#print axioms Tig.journal_projection
#print axioms Tig.recoverable_cuts
#print axioms Tig.restart_recovery
#print axioms Tig.acknowledged_readback
#print axioms Tig.init_ready
#print axioms Tig.fork_ready
#print axioms Tig.patch_ready
#print axioms Tig.merge_ready
#print axioms Tig.Ready.recover
#print axioms Tig.save_closed
#print axioms Tig.fold_closed
#print axioms Tig.edit_closed
#print axioms Tig.Fresh.grows
#print axioms Tig.flush_snapshot
#print axioms Tig.bucket_equal
#print axioms Tig.snapshot_equal
#print axioms Tig.dispatch_cat
#print axioms Tig.read_after_restart
#print axioms Tig.dispatch_recover
#print axioms Tig.Probe.real_recover_iff
#print axioms Tig.Probe.real_audit_iff
#print axioms Tig.routed
#print axioms Tig.routed_zero
#print axioms Tig.routed_three
#print axioms Tig.entry
#print axioms Tig.transact_ok
#print axioms Tig.broken_stdout
#print axioms Tig.audit_all
#print axioms Tig.reopened_noABA
#print axioms Tig.merge_origin
#print axioms Tig.guarded_result
#print axioms Tig.dispatch_guard
#print axioms Tig.conflict_exit
#print axioms Tig.no_lost_receipt
#print axioms Tig.classify
#print axioms Tig.cat_bytes
#print axioms Tig.listing
#print axioms Tig.keep_old
#print axioms Tig.edit_origin
EOF
    lean -DwarningAsError=true "$out/Dependencies.lean"
}
