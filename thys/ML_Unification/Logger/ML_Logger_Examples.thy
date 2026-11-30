\<^marker>\<open>creator "Kevin Kappelmann"\<close>
subsection \<open>Examples\<close>
theory ML_Logger_Examples
  imports
    ML_Attributes
    ML_Logger
    Setup_Result_Command
begin

text \<open>First some simple, barebone logging: print some information.\<close>
ML_command\<open>
  \<comment> \<open>the following two are equivalent\<close>
  val _ = Logger.log Logger.root Logger.INFO @{context} (K "hello root logger")
  val _ = @{log Logger.INFO Logger.root} @{context} (K "hello root logger")
\<close>

ML_command\<open>
  val logger = Logger.root
  val _ = @{log} @{context} (K "hello root logger")
  \<comment> \<open>\<open>@{log}\<close> is equivalent to \<open>Logger.log logger Logger.INFO\<close>\<close>
\<close>

text \<open>To guarantee the existence of a "logger" in an ML structure, one should use the
\<open>HAS_LOGGER\<close> signature.\<close>
ML\<open>
  structure My_Struct : sig
    include HAS_LOGGER
    val get_n :  Proof.context -> int
  end = struct
    val logger = Logger.setup_new_logger Logger.root "My_Struct"
    fun get_n ctxt = (@{log} ctxt (K "retrieving n..."); 42)
  end
\<close>

ML_command\<open>val n = My_Struct.get_n @{context}\<close>

text\<open>We can set up a hierarchy of loggers\<close>
ML\<open>
  val logger = Logger.root
  val parent1 = Logger.setup_new_logger Logger.root "Parent1"
  val child1 = Logger.setup_new_logger parent1 "Child1"
  val child2 = Logger.setup_new_logger parent1 "Child2"

  val parent2 = Logger.setup_new_logger Logger.root "Parent2"
\<close>

ML_command\<open>
  (@{log Logger.INFO Logger.root} @{context} (K "Hello root logger");
  @{log Logger.INFO parent1} @{context} (K "Hello parent1");
  @{log Logger.INFO child1} @{context} (K "Hello child1");
  @{log Logger.INFO child2} @{context} (K "Hello child2");
  @{log Logger.INFO parent2} @{context} (K "Hello parent2"))
\<close>

text \<open>We can use different log levels to show/surpress messages. The log levels are based on
Apache's Log4J 2 \<^url>\<open>https://logging.apache.org/log4j/2.x/manual/customloglevels.html\<close>.\<close>
ML_command\<open>@{log Logger.DEBUG parent1} @{context} (K "Hello parent1")\<close> \<comment>\<open>prints nothings\<close>
declare [[ML_map_context \<open>Logger.set_log_level parent1 Logger.DEBUG\<close>]]
ML_command\<open>@{log Logger.DEBUG parent1} @{context} (K "Hello parent1")\<close> \<comment>\<open>prints message\<close>
ML_command\<open>Logger.ALL\<close> \<comment>\<open>ctrl+click on the value to see all log levels\<close>

text \<open>We can set options for all loggers below a given logger. Below, we set the log level for all
loggers below (and including) \<^ML>\<open>parent1\<close> to error, thus disabling warning messages.\<close>
ML_command\<open>
  (@{log Logger.WARN parent1} @{context} (K "Warning from parent1");
  @{log Logger.WARN child1} @{context} (K "Warning from child1"))
\<close>
declare [[ML_map_context \<open>Logger.set_log_levels parent1 Logger.ERR\<close>]]
ML_command\<open>
  (@{log Logger.WARN parent1} @{context} (K "Warning from parent1");
  @{log Logger.WARN child1} @{context} (K "Warning from child1"))
\<close>
declare [[ML_map_context \<open>Logger.set_log_levels parent1 Logger.INFO\<close>]]

text \<open>We can set message filters.\<close>

declare [[ML_map_context \<open>Logger.set_msg_filters Logger.root (match_string "Third")\<close>]]
ML_command\<open>
  (@{log Logger.INFO parent1} @{context} (K "First message");
  @{log Logger.INFO child1} @{context} (K "Second message");
  @{log Logger.INFO child2} @{context} (K "Third message");
  @{log Logger.INFO parent2} @{context} (K "Fourth message"))
\<close>
declare [[ML_map_context \<open>Logger.set_msg_filters Logger.root (K true)\<close>]]

text \<open>One can also use different output channels (e.g. files) and hide/show some additional
logging information. Ctrl+click on below values and explore.\<close>
ML_command\<open>Logger.set_output; Logger.set_show_logger; Logging_Antiquotation.show_log_pos\<close>

text \<open>To set up loggers outside ML environments,
@{theory ML_Unification.Setup_Result_Command} contains the command @{command setup_result}.\<close>
setup_result some_logger = \<open>Logger.new_logger Logger.root "Some_Logger"\<close>

text \<open>Note that loggers are global ML values. Their configuration, however, can be changed locally
by declarations:\<close>
locale foo
begin
declare [[ML_map_context \<open>Logger.set_log_level some_logger Logger.OFF\<close>]]
text \<open>The following is not shown:\<close>
ML_command\<open>@{log Logger.INFO some_logger} @{context} (K "Hello local world")\<close>
end

text \<open>The following is shown:\<close>
ML_command\<open>@{log Logger.INFO some_logger} @{context} (K "Hello world")\<close>

context foo
begin
text \<open>The following is not shown:\<close>
ML_command\<open>@{log Logger.INFO some_logger} @{context} (K "Hello local world")\<close>
end

text \<open>Let us delete it again.\<close>
declare [[ML_map_context \<open>Logger.delete_logger some_logger\<close>]]
text \<open>The logger can no longer be found in the logger hierarchy\<close>
ML_command\<open>@{log Logger.INFO some_logger} @{context} (K "Hello world")\<close>

end
